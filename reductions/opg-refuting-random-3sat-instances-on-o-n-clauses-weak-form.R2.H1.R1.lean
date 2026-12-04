import OMAReductions.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2
import Mathlib

/-!
On a well-formed input the number of clauses is `d*n`. Count the clauses
in the payload and take the fraction `δ/d` of that count. This avoids
interpreting either binary header or using its magnitude to bound the scan.
The first pass uses unary markers for the counted clauses. The second pass
writes the new header and copies the requested prefix.
-/

namespace OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1

open OMA.S_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form


private def encodeLiteral {n : ℕ} (literal : Fin n × Bool) : List Bool :=
  literal.2 :: encNat literal.1

private def encodeClause {n : ℕ} (clause : Fin 3 → Fin n × Bool) : List Bool :=
  (List.finRange 3).flatMap (fun k => encodeLiteral (clause k))

private def encodeInst {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) : List Bool :=
  encNat n ++ encNat m ++ (List.finRange m).flatMap (fun j => encodeClause (I j))

/-- Read a framed natural number without interpreting its bits. -/
private def scanNat : List Bool → Option (List Bool × List Bool)
  | true :: bit :: rest => do
      let (code, tail) ← scanNat rest
      pure (true :: bit :: code, tail)
  | false :: false :: rest => some ([false, false], rest)
  | _ => none

private theorem scanNat_bits (bits rest : List Bool) :
    scanNat (bits.flatMap (fun bit => [true, bit]) ++ [false, false] ++ rest) =
      some (bits.flatMap (fun bit => [true, bit]) ++ [false, false], rest) := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, scanNat, ih]
    rfl

theorem scanNat_encNat (k : ℕ) (rest : List Bool) :
    scanNat (encNat k ++ rest) = some (encNat k, rest) :=
  scanNat_bits (Nat.bits k) rest

private def scanLiteral : List Bool → Option (List Bool × List Bool)
  | [] => none
  | sign :: rest => do
      let (code, tail) ← scanNat rest
      pure (sign :: code, tail)

theorem scanLiteral_spec {n : ℕ} (lit : Fin n × Bool) (rest : List Bool) :
    scanLiteral (encodeLiteral lit ++ rest) = some (encodeLiteral lit, rest) := by
  change (do
    let (code, tail) ← scanNat (encNat lit.1 ++ rest)
    pure (lit.2 :: code, tail)) = _
  rw [scanNat_encNat]
  rfl

private def scanClause (input : List Bool) : Option (List Bool × List Bool) := do
  let (first, rest) ← scanLiteral input
  let (second, rest) ← scanLiteral rest
  let (third, rest) ← scanLiteral rest
  pure (first ++ second ++ third, rest)

theorem encodeClause_three {n : ℕ} (C : Fin 3 → Fin n × Bool) :
    encodeClause C =
      encodeLiteral (C 0) ++ encodeLiteral (C 1) ++ encodeLiteral (C 2) := by
  simp [encodeClause, List.finRange_succ, List.append_assoc, Fin.succ]

theorem scanClause_spec {n : ℕ} (C : Fin 3 → Fin n × Bool) (rest : List Bool) :
    scanClause (encodeClause C ++ rest) = some (encodeClause C, rest) := by
  simp [encodeClause_three, List.append_assoc, scanClause, scanLiteral_spec]

private def scanClauses : ℕ → List Bool → Option (List (List Bool))
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, bit :: bits => do
      let (clause, rest) ← scanClause (bit :: bits)
      let clauses ← scanClauses fuel rest
      pure (clause :: clauses)

theorem encodeClause_nonempty {n : ℕ} (C : Fin 3 → Fin n × Bool) :
    encodeClause C ≠ [] := by
  simp [encodeClause_three, encodeLiteral]

theorem scanClauses_spec {n : ℕ} (clauses : List (Fin 3 → Fin n × Bool))
    (fuel : ℕ) (enough : clauses.length ≤ fuel) :
    scanClauses fuel (clauses.flatMap encodeClause) = some (clauses.map encodeClause) := by
  induction clauses generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons C Cs ih =>
      cases fuel with
      | zero => simp at enough
      | succ fuel =>
        rw [List.flatMap_cons, List.map_cons]
        have ht : Cs.length ≤ fuel := by simpa using enough
        have hs := scanClause_spec C (Cs.flatMap encodeClause)
        have hi := ih fuel ht
        cases hc : encodeClause C with
        | nil => exact (encodeClause_nonempty C hc).elim
        | cons bit bits =>
          simp only [hc, List.cons_append] at hs
          rw [List.cons_append, scanClauses, hs]
          change (do
            let cs ← scanClauses fuel (Cs.flatMap encodeClause)
            pure ((bit :: bits) :: cs)) = _
          rw [hi]
          rfl

theorem clauses_length_le_payload {n : ℕ} (clauses : List (Fin 3 → Fin n × Bool)) :
    clauses.length ≤ (clauses.flatMap encodeClause).length := by
  induction clauses with
  | nil => simp
  | cons C Cs ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have hc : 0 < (encodeClause C).length :=
        List.length_pos_iff_ne_nil.mpr (encodeClause_nonempty C)
      omega

private def announceClauseCount (input : List Bool) : List Bool :=
  ((do
    let (header, tail) ← scanNat input
    let (_, payload) ← scanNat tail
    let clauses ← scanClauses payload.length payload
    pure (header ++ List.replicate clauses.length true ++ [false] ++ payload))
    : Option (List Bool)).getD []

theorem announceClauseCount_spec {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    announceClauseCount (encodeInst I) =
      encNat n ++ List.replicate m true ++ [false] ++
        (List.finRange m).flatMap (fun j => encodeClause (I j)) := by
  let clauses := (List.finRange m).map I
  have hlen : clauses.length = m := by simp [clauses]
  rw [encodeInst, ← List.flatMap_map I encodeClause]
  change announceClauseCount (encNat n ++ encNat m ++ clauses.flatMap encodeClause) =
    encNat n ++ List.replicate m true ++ [false] ++ clauses.flatMap encodeClause
  rw [List.append_assoc]
  rw [announceClauseCount, scanNat_encNat]
  change ((do
    let (_, payload) ← scanNat (encNat m ++ clauses.flatMap encodeClause)
    let cs ← scanClauses payload.length payload
    pure (encNat n ++ List.replicate cs.length true ++ [false] ++ payload))
    : Option (List Bool)).getD [] = _
  rw [scanNat_encNat]
  change ((do
    let cs ← scanClauses (clauses.flatMap encodeClause).length (clauses.flatMap encodeClause)
    pure (encNat n ++ List.replicate cs.length true ++ [false] ++ clauses.flatMap encodeClause))
    : Option (List Bool)).getD [] = _
  rw [scanClauses_spec clauses _ (clauses_length_le_payload clauses)]
  change encNat n ++ List.replicate (clauses.map encodeClause).length true ++ [false] ++
    clauses.flatMap encodeClause = _
  simp [hlen]


/-- Unary count terminated by a false bit, immediately before the raw clause payload. -/
private def scanUnary : List Bool → Option (ℕ × List Bool)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => do
      let (count, tail) ← scanUnary rest
      pure (count + 1, tail)

theorem scanUnary_spec (m : ℕ) (rest : List Bool) :
    scanUnary (List.replicate m true ++ [false] ++ rest) = some (m, rest) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, List.cons_append, scanUnary, ih]
      rfl

/-- Re-encode a prefix based on its fraction of the counted clauses. -/
private def cutAnnouncedClauses (fraction : ℚ) (input : List Bool) : List Bool :=
  ((do
    let (header, tail) ← scanNat input
    let (m, payload) ← scanUnary tail
    let clauses ← scanClauses payload.length payload
    let k := ⌊fraction * (m : ℚ)⌋.toNat
    pure (header ++ encNat k ++ (clauses.take k).flatten))
    : Option (List Bool)).getD []

private theorem take_clauses {n k m : ℕ} (le : k ≤ m)
    (I : Fin m → Fin 3 → Fin n × Bool) :
    ((List.finRange m).map (fun j => encodeClause (I j))).take k =
      (List.finRange k).map (fun j => encodeClause (I (Fin.castLE le j))) := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left le]
  · intro i hi hj
    simp [Fin.castLE]

theorem cutAnnouncedClauses_spec {n m : ℕ} (fraction : ℚ)
    (I : Fin m → Fin 3 → Fin n × Bool) (le : ⌊fraction * (m : ℚ)⌋.toNat ≤ m) :
    cutAnnouncedClauses fraction (announceClauseCount (encodeInst I)) =
      encodeInst (fun j : Fin ⌊fraction * (m : ℚ)⌋.toNat => I (Fin.castLE le j)) := by
  let clauses := (List.finRange m).map I
  have payload : (List.finRange m).flatMap (fun j => encodeClause (I j)) =
      clauses.flatMap encodeClause := by simp [clauses, List.flatMap_map]
  rw [announceClauseCount_spec, payload]
  have header :
      encNat n ++ List.replicate m true ++ [false] ++ clauses.flatMap encodeClause =
        encNat n ++ (List.replicate m true ++ [false] ++ clauses.flatMap encodeClause) :=
    by simp [List.append_assoc]
  rw [header, cutAnnouncedClauses, scanNat_encNat]
  change ((do
    let (count, rest) ← scanUnary (List.replicate m true ++ [false] ++ clauses.flatMap encodeClause)
    let cs ← scanClauses rest.length rest
    let k := ⌊fraction * (count : ℚ)⌋.toNat
    pure (encNat n ++ encNat k ++ (cs.take k).flatten))
    : Option (List Bool)).getD [] = _
  rw [scanUnary_spec]
  change ((do
    let cs ← scanClauses (clauses.flatMap encodeClause).length (clauses.flatMap encodeClause)
    pure (encNat n ++ encNat ⌊fraction * (m : ℚ)⌋.toNat ++
      (cs.take ⌊fraction * (m : ℚ)⌋.toNat).flatten))
    : Option (List Bool)).getD [] = _
  rw [scanClauses_spec clauses _ (clauses_length_le_payload clauses)]
  change encNat n ++ encNat ⌊fraction * (m : ℚ)⌋.toNat ++
    (((List.finRange m).map I |>.map encodeClause).take ⌊fraction * (m : ℚ)⌋.toNat).flatten = _
  rw [List.map_map]
  exact congrArg (fun cs => encNat n ++ encNat ⌊fraction * (m : ℚ)⌋.toNat ++ cs.flatten)
    (take_clauses le I)

/-- A fixed fraction of the actual clause count gives the required rational-density prefix. -/
theorem cutIntegerDensity (δ : ℚ) (d n : ℕ) (hδ : 0 < δ) (hd : δ ≤ (d : ℚ))
    (I : Fin (d * n) → Fin 3 → Fin n × Bool) (le : ⌊δ * (n : ℚ)⌋.toNat ≤ d * n) :
    cutAnnouncedClauses (δ / (d : ℚ)) (announceClauseCount (encodeInst I)) =
      encodeInst (fun j : Fin ⌊δ * (n : ℚ)⌋.toNat => I (Fin.castLE le j)) := by
  have dpos : (0 : ℚ) < d := hδ.trans_le hd
  have size : ((δ / (d : ℚ)) * ((d * n : ℕ) : ℚ)) = δ * (n : ℚ) := by
    push_cast
    field_simp
  have floor_size := congrArg (fun x : ℚ => ⌊x⌋.toNat) size
  have alt : ⌊δ / (d : ℚ) * ((d * n : ℕ) : ℚ)⌋.toNat ≤ d * n :=
    floor_size.symm ▸ le
  have prefix_agrees (k l : ℕ) (hl : k = l) (hk : k ≤ d * n) (hl' : l ≤ d * n) :
      encodeInst (fun j : Fin k => I (Fin.castLE hk j)) =
      encodeInst (fun j : Fin l => I (Fin.castLE hl' j)) := by
    subst l
    rfl
  exact (cutAnnouncedClauses_spec (δ / (d : ℚ)) I alt).trans
    (prefix_agrees _ _ floor_size alt le)


private theorem encodeInst_eq {n m : ℕ} (I : Fin m → Fin 3 → Fin n × Bool) :
    encodeInst I = encInst I := rfl

/-- A scanner with three literal positions counts clauses using unary markers.
The scanner never decodes the number in either binary input header. -/
def H1 : Prop := Nonempty (Turing.TM2ComputableInPolyTime id id announceClauseCount)

/-- For a fixed fraction, a second scan computes the new count from the unary tally,
rewrites the clause count header, and copies the corresponding prefix. -/
def H2 : Prop := ∀ q : ℚ, 0 ≤ q → q ≤ 1 →
  Nonempty (Turing.TM2ComputableInPolyTime id id (cutAnnouncedClauses q))

/-- Composition when the first machine outputs a raw list of Boolean symbols. -/
def H3 : Prop := ∀ (cut : List Bool → List Bool),
  Nonempty (Turing.TM2ComputableInPolyTime id id cut) →
  (∀ (rewrite : List Bool → List Bool),
    Nonempty (Turing.TM2ComputableInPolyTime id id rewrite) →
    Nonempty (Turing.TM2ComputableInPolyTime id id (rewrite ∘ cut))) ∧
  (∀ (test : List Bool → Bool),
    Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) test) →
    Nonempty (Turing.TM2ComputableInPolyTime id (fun b : Bool => [b]) (test ∘ cut)))

theorem main : H1 → H2 → H3 →
    OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2.H1 := by
  intro scan rewrite comp δ d hδ hd f hf
  have dpos : (0 : ℚ) < d := hδ.trans_le hd
  let q : ℚ := δ / (d : ℚ)
  have hq0 : 0 ≤ q := div_nonneg hδ.le dpos.le
  have hq1 : q ≤ 1 := (div_le_iff₀ dpos).mpr (by simpa using hd)
  have firstTwo := (comp announceClauseCount scan).1 (cutAnnouncedClauses q) (rewrite q hq0 hq1)
  let prep := cutAnnouncedClauses q ∘ announceClauseCount
  refine ⟨f ∘ prep, (comp prep firstTwo).2 f hf, ?_⟩
  intro n I le
  change f (cutAnnouncedClauses q (announceClauseCount (encInst I))) =
    f (encInst (fun j : Fin ⌊δ * (n : ℚ)⌋.toNat => I (Fin.castLE le j)))
  rw [← encodeInst_eq I, cutIntegerDensity δ d n hδ hd I le, encodeInst_eq]

end OMA.R_opg_refuting_random_3sat_instances_on_o_n_clauses_weak_form_R2_H1_R1



