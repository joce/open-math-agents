import OMAReductions.R_opg_jorgensens_conjecture_R1
import Mathlib

/-!
At order nine, minimum degree six leaves at most two missing neighbors.
A triangle supplies three singleton branches. The six remaining vertices
admit three compatible pairs, and a saturated four-cycle in the complement
is the only obstruction to their mutual adjacency. A swap with the third
pair repairs it.
-/

namespace OMA.R_opg_jorgensens_conjecture_R1_H2_R1

namespace JorgensenNine

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem exists_outside (s : Finset V) (h : s.card < Fintype.card V) :
    ∃ v : V, v ∉ s := by
  by_contra! h'
  have hs : (Finset.univ : Finset V) ⊆ s := fun v _ => h' v
  have hc := Finset.card_le_card hs
  simp at hc
  omega

private theorem card_closed_nonNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (insert v (Gᶜ.neighborFinset v)).card = Fintype.card V - G.degree v := by
  have h : insert v (Gᶜ.neighborFinset v) = (G.neighborFinset v)ᶜ := by
    ext w
    by_cases hw : w = v
    · simp [hw]
    · simp [hw, G.compl_adj, Ne.symm hw]
  rw [h, Finset.card_compl, G.card_neighborFinset_eq_degree]

theorem triangle_of_degree_nine (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9) (hdeg : ∀ v, 6 ≤ G.degree v) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj a c ∧ G.Adj b c := by
  let bad (v : V) := insert v (Gᶜ.neighborFinset v)
  have hc (v : V) : (bad v).card ≤ 3 := by
    dsimp [bad]
    rw [card_closed_nonNeighbors, hcard]
    have h := hdeg v
    omega
  have adj_of_good (u v : V) (h : v ∉ bad u) : G.Adj u v := by
    simp [bad, G.compl_adj] at h
    exact h.2 (Ne.symm h.1)
  obtain ⟨a, _⟩ := exists_outside (∅ : Finset V) (by simp [hcard])
  obtain ⟨b, hb⟩ := exists_outside (bad a) (by rw [hcard]; have := hc a; omega)
  have hu : (bad a ∪ bad b).card < Fintype.card V := by
    rw [hcard]
    have h := Finset.card_union_le (bad a) (bad b)
    have h0 := hc a
    have h1 := hc b
    omega
  obtain ⟨c, hcs⟩ := exists_outside _ hu
  simp only [Finset.mem_union, not_or] at hcs
  exact ⟨a, b, c, adj_of_good a b hb, adj_of_good a c hcs.1, adj_of_good b c hcs.2⟩

private def allowed (D : SimpleGraph V) (S : Finset V) : SimpleGraph {u // u ∉ S} where
  Adj u v := u ≠ v ∧ ¬D.Adj u.val v.val ∧
    ∀ s ∈ S, ¬(D.Adj u.val s ∧ D.Adj v.val s)
  symm := ⟨fun _u _v h =>
    ⟨Ne.symm h.1, fun h' => h.2.1 h'.symm,
      fun s hs hh => h.2.2 s hs ⟨hh.2, hh.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

omit [Fintype V] [DecidableEq V] in
private theorem allowed_bad_owner (D : SimpleGraph V) (S : Finset V)
    {u v : {w // w ∉ S}} (h : (allowed D S)ᶜ.Adj u v) :
    ∃ o : V, D.Adj u.val o ∧ (o = v.val ∨ o ∈ S ∧ D.Adj v.val o) := by
  rw [SimpleGraph.compl_adj] at h
  by_cases hv : D.Adj u.val v.val
  · exact ⟨v.val, hv, Or.inl rfl⟩
  · have hs : ¬ (∀ s ∈ S, ¬(D.Adj u.val s ∧ D.Adj v.val s)) :=
      fun hs => h.2 ⟨h.1, hv, hs⟩
    push Not at hs
    obtain ⟨s, hs, hu, hv⟩ := hs
    exact ⟨s, hu, Or.inr ⟨hs, hv⟩⟩

private theorem at_most_two_implies_same {D : SimpleGraph V} [DecidableRel D.Adj]
    (hD : ∀ v, (D.neighborFinset v).card ≤ 2)
    {o u v w : V} (huv : u ≠ v) (huw : u ≠ w)
    (hu : D.Adj u o) (hv : D.Adj v o) (hw : D.Adj w o) : v = w := by
  by_contra hvw
  have hsub : ({u, v, w} : Finset V) ⊆ D.neighborFinset o := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [D.mem_neighborFinset]
    rcases hx with h | h | h
    · simpa [h] using hu.symm
    · simpa [h] using hv.symm
    · simpa [h] using hw.symm
  have hc := Finset.card_le_card hsub
  simp [huv, huw, hvw] at hc
  have he := hD o
  rw [D.card_neighborFinset_eq_degree] at he
  omega

theorem allowed_min_degree (D : SimpleGraph V) [DecidableRel D.Adj] (S : Finset V)
    [DecidableRel (allowed D S).Adj] (hD : ∀ v, (D.neighborFinset v).card ≤ 2)
    (hsix : Fintype.card {v // v ∉ S} = 6) :
    ∀ u : {v // v ∉ S}, 3 ≤ (allowed D S).degree u := by
  classical
  intro u
  let F := allowed D S
  let N := Fᶜ.neighborFinset u
  have ex (v : {v // v ∈ N}) :=
    allowed_bad_owner D S ((Fᶜ.mem_neighborFinset u v.val).mp v.property)
  let f (v : {v // v ∈ N}) : {o // o ∈ D.neighborFinset u.val} :=
    ⟨(ex v).choose, (D.mem_neighborFinset _ _).mpr (ex v).choose_spec.1⟩
  have hinj : Function.Injective f := by
    intro v w heq
    have he : (ex v).choose = (ex w).choose := congrArg Subtype.val heq
    apply Subtype.ext
    apply Subtype.ext
    rcases (ex v).choose_spec.2 with hv | ⟨hvs, hv⟩ <;>
      rcases (ex w).choose_spec.2 with hw | ⟨hws, hw⟩
    · exact hv.symm.trans (he.trans hw)
    · exact False.elim (v.val.property (hv ▸ (he.symm ▸ hws)))
    · exact False.elim (w.val.property (hw ▸ (he ▸ hvs)))
    · have huv : u.val ≠ v.val.val := fun hh =>
        ((Fᶜ.mem_neighborFinset u v.val).mp v.property).ne (Subtype.ext hh)
      have huw : u.val ≠ w.val.val := fun hh =>
        ((Fᶜ.mem_neighborFinset u w.val).mp w.property).ne (Subtype.ext hh)
      exact at_most_two_implies_same hD huv huw (ex v).choose_spec.1 hv (he.symm ▸ hw)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_coe] at hc
  have hN : N.card ≤ 2 := hc.trans (hD u.val)
  have hclose := card_closed_nonNeighbors F u
  change (insert u N).card = _ at hclose
  rw [Finset.card_insert_of_notMem (Fᶜ.notMem_neighborFinset_self u), hsix] at hclose
  change N.card + 1 = 6 - F.degree u at hclose
  change 3 ≤ F.degree u
  generalize hd : F.degree u = d at hclose ⊢
  omega

end JorgensenNine


namespace JorgensenMatching

open SimpleGraph

private def index : Fin 6 → Fin 6 → Fin 15 :=
  ![![0, 0, 1, 2, 3, 4], ![0, 0, 5, 6, 7, 8], ![1, 5, 0, 9, 10, 11], ![2, 6, 9, 0, 12, 13], ![3, 7, 10, 12, 0, 14], ![4, 8, 11, 13, 14, 0]]

private def leftEnd : Fin 15 → Fin 6 := ![0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4]
private def rightEnd : Fin 15 → Fin 6 := ![1, 2, 3, 4, 5, 2, 3, 4, 5, 3, 4, 5, 4, 5, 5]

private def adj (g : Fin 15 → Bool) (x y : Fin 6) : Bool :=
  if x = y then false else g (index x y)

private def pairings : List (Fin 6 ↪ Fin 6) :=
  [⟨![0, 1, 2, 3, 4, 5], by decide⟩,
    ⟨![0, 1, 2, 4, 3, 5], by decide⟩,
    ⟨![0, 1, 2, 5, 3, 4], by decide⟩,
    ⟨![0, 2, 1, 3, 4, 5], by decide⟩,
    ⟨![0, 2, 1, 4, 3, 5], by decide⟩,
    ⟨![0, 2, 1, 5, 3, 4], by decide⟩,
    ⟨![0, 3, 1, 2, 4, 5], by decide⟩,
    ⟨![0, 3, 1, 4, 2, 5], by decide⟩,
    ⟨![0, 3, 1, 5, 2, 4], by decide⟩,
    ⟨![0, 4, 1, 2, 3, 5], by decide⟩,
    ⟨![0, 4, 1, 3, 2, 5], by decide⟩,
    ⟨![0, 4, 1, 5, 2, 3], by decide⟩,
    ⟨![0, 5, 1, 2, 3, 4], by decide⟩,
    ⟨![0, 5, 1, 3, 2, 4], by decide⟩,
    ⟨![0, 5, 1, 4, 2, 3], by decide⟩]

private def dense (g : Fin 15 → Bool) : Bool :=
  (List.finRange 6).all fun x => decide (3 ≤ (List.finRange 6).countP (adj g x))

private def matchExists (g : Fin 15 → Bool) : Bool :=
  pairings.any fun p => adj g (p 0) (p 1) && adj g (p 2) (p 3) && adj g (p 4) (p 5)

private theorem decode (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (x y : Fin 6) :
    adj (fun e => decide (G.Adj (leftEnd e) (rightEnd e))) x y = true ↔ G.Adj x y := by
  fin_cases x <;> fin_cases y <;> simp [adj, index, leftEnd, rightEnd, G.adj_comm]
  all_goals exact G.adj_comm _ _

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem matching_cases :
    ∀ g : Fin 15 → Bool, dense g = true → matchExists g = true := by
  decide +kernel

theorem matching_on_six (hCases : ∀ g : Fin 15 → Bool, dense g = true → matchExists g = true)
    (G : SimpleGraph (Fin 6)) [DecidableRel G.Adj] (hG : ∀ x, 3 ≤ G.degree x) :
    ∃ f : Fin 6 ↪ Fin 6, G.Adj (f 0) (f 1) ∧ G.Adj (f 2) (f 3) ∧ G.Adj (f 4) (f 5) := by
  let g (e : Fin 15) := decide (G.Adj (leftEnd e) (rightEnd e))
  have hdense : dense g = true := by
    apply List.all_eq_true.mpr
    intro x hx
    apply decide_eq_true_eq.mpr
    rw [List.countP_eq_length_filter]
    have hnodup : ((List.finRange 6).filter (adj g x)).Nodup :=
      (by decide : (List.finRange 6).Nodup).filter _
    rw [← List.toFinset_card_of_nodup hnodup, List.toFinset_filter, List.toFinset_finRange]
    have hset : Finset.univ.filter (fun y => adj g x y = true) = G.neighborFinset x := by
      ext y
      simp [g, decode]
    rw [hset, G.card_neighborFinset_eq_degree]
    exact hG x
  obtain ⟨f, _, hf⟩ := List.any_eq_true.mp (hCases g hdense)
  simp only [Bool.and_eq_true] at hf
  exact ⟨f, (decode G _ _).mp hf.1.1, (decode G _ _).mp hf.1.2, (decode G _ _).mp hf.2⟩

end JorgensenMatching


namespace JorgensenRepair

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private def HasK6 (G : SimpleGraph V) : Prop :=
  ∃ B : Fin 6 → Set V,
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧
    ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y

omit [Fintype V] [DecidableEq V] in
private theorem singleton_connected (G : SimpleGraph V) (x : V) :
    (G.induce ({x} : Set V)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨x, by simp⟩⟩ }
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  have he : u = v := (Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm
  have he' : (⟨u, hu⟩ : {v // v ∈ ({x} : Set V)}) = ⟨v, hv⟩ := Subtype.ext he
  rw [he']

omit [Fintype V] [DecidableEq V] in
private theorem pair_connected (G : SimpleGraph V) {x y : V} (ha : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Connected := by
  refine { preconnected := ?_, nonempty := ⟨⟨x, by simp⟩⟩ }
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact SimpleGraph.Adj.reachable ha
  · exact SimpleGraph.Adj.reachable ha.symm
  · exact SimpleGraph.Reachable.refl _

omit [Fintype V] [DecidableEq V] in
private theorem member_pair (p : Fin 3 × Fin 2 → V) (i : Fin 3) (x : V) :
    x ∈ ({p (i, 0), p (i, 1)} : Set V) ↔ ∃ t : Fin 2, x = p (i, t) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
  · rintro ⟨t, ht⟩
    fin_cases t
    · exact Or.inl ht
    · exact Or.inr ht

omit [Fintype V] [DecidableEq V] in
private theorem minor_of_pairs (G : SimpleGraph V) (s : Fin 3 ↪ V)
    (p : Fin 3 × Fin 2 ↪ V)
    (hd : ∀ i j, s i ≠ p j)
    (hs : ∀ i j, i ≠ j → G.Adj (s i) (s j))
    (hp : ∀ i, G.Adj (p (i, 0)) (p (i, 1)))
    (hsp : ∀ i j, ∃ t, G.Adj (s i) (p (j, t)))
    (hpp : ∀ i j, i ≠ j → ∃ t u, G.Adj (p (i, t)) (p (j, u))) :
    HasK6 G := by
  let B : Fin 3 ⊕ Fin 3 → Set V :=
    Sum.elim (fun i => {s i}) (fun i => {p (i, 0), p (i, 1)})
  let e : Fin 6 ≃ Fin 3 ⊕ Fin 3 := (@finSumFinEquiv 3 3).symm
  have hNon : ∀ i, (B i).Nonempty := by
    rintro (i | i)
    · exact ⟨s i, by simp [B]⟩
    · exact ⟨p (i, 0), by simp [B]⟩
  have hDis : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    cases i with
    | inl i =>
      change x ∈ ({s i} : Set V) at hx
      have hxi := Set.mem_singleton_iff.mp hx
      cases j with
      | inl j =>
        change x ∈ ({s j} : Set V) at hy
        have hxj := Set.mem_singleton_iff.mp hy
        exact hij (congrArg Sum.inl (s.injective (hxi.symm.trans hxj)))
      | inr j =>
        obtain ⟨t, ht⟩ := (member_pair p j x).mp hy
        exact hd i (j, t) (hxi.symm.trans ht)
    | inr i =>
      obtain ⟨t, ht⟩ := (member_pair p i x).mp hx
      cases j with
      | inl j =>
        change x ∈ ({s j} : Set V) at hy
        exact hd j (i, t) ((Set.mem_singleton_iff.mp hy).symm.trans ht)
      | inr j =>
        obtain ⟨u, hu⟩ := (member_pair p j x).mp hy
        have eq := p.injective (ht.symm.trans hu)
        exact hij (congrArg Sum.inr (congrArg Prod.fst eq))
  have hConn : ∀ i, (G.induce (B i)).Connected := by
    rintro (i | i)
    · exact singleton_connected G (s i)
    · exact pair_connected G (hp i)
  have hAll : ∀ i j, i ≠ j → ∃ x ∈ B i, ∃ y ∈ B j, G.Adj x y := by
    intro i j hij
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact ⟨s i, by simp [B], s j, by simp [B], hs i j (fun h => hij (congrArg Sum.inl h))⟩
      | inr j =>
        obtain ⟨t, ht⟩ := hsp i j
        exact ⟨s i, by simp [B], p (j, t), (member_pair p j _).mpr ⟨t, rfl⟩, ht⟩
    | inr i =>
      cases j with
      | inl j =>
        obtain ⟨t, ht⟩ := hsp j i
        exact ⟨p (i, t), (member_pair p i _).mpr ⟨t, rfl⟩, s j, by simp [B], ht.symm⟩
      | inr j =>
        obtain ⟨t, u, h⟩ := hpp i j (fun h => hij (congrArg Sum.inr h))
        exact ⟨p (i, t), (member_pair p i _).mpr ⟨t, rfl⟩,
          p (j, u), (member_pair p j _).mpr ⟨u, rfl⟩, h⟩
  exact ⟨B ∘ e, fun i => hNon (e i),
    fun i j hij => hDis (e i) (e j) (fun h => hij (e.injective h)),
    fun i => hConn (e i),
    fun i j hij => hAll (e i) (e j) (fun h => hij (e.injective h))⟩

private theorem saturated_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : ∀ v, (Gᶜ.neighborFinset v).card ≤ 2)
    {v a b w : V} (hab : a ≠ b) (hva : Gᶜ.Adj v a) (hvb : Gᶜ.Adj v b)
    (hvw : v ≠ w) (haw : a ≠ w) (hbw : b ≠ w) : G.Adj v w := by
  by_contra hn
  have hcw := (G.compl_adj v w).mpr ⟨hvw, hn⟩
  have hsub : ({a, b, w} : Finset V) ⊆ Gᶜ.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Gᶜ.mem_neighborFinset]
    rcases hx with e | e | e
    · simpa [e] using hva
    · simpa [e] using hvb
    · simpa [e] using hcw
  have hle := Finset.card_le_card hsub
  simp only [Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
    hab, haw, hbw, or_false, not_false_eq_true, Finset.card_singleton] at hle
  have hd := hc v
  omega

private def shuffle : Fin 3 × Fin 2 ↪ Fin 3 × Fin 2 :=
  ⟨fun x => ![![(0, 0), (2, 0)], ![(0, 1), (2, 1)], ![(1, 0), (1, 1)]] x.1 x.2,
    by decide⟩

/-- Only a saturated four-cycle in the complement can prevent the
candidate pairs from giving a clique minor, and the third pair repairs it. -/
theorem repair_pairs (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : ∀ v, (Gᶜ.neighborFinset v).card ≤ 2)
    (s : Fin 3 ↪ V) (p : Fin 3 × Fin 2 ↪ V)
    (hd : ∀ i j, s i ≠ p j)
    (hs : ∀ i j, i ≠ j → G.Adj (s i) (s j))
    (hp : ∀ i, G.Adj (p (i, 0)) (p (i, 1)))
    (hsp : ∀ i j, ∃ t, G.Adj (s i) (p (j, t))) :
    HasK6 G := by
  classical
  by_cases h : ∀ i j, i ≠ j → ∃ t u : Fin 2, G.Adj (p (i, t)) (p (j, u))
  · exact minor_of_pairs G s p hd hs hp hsp h
  · push Not at h
    obtain ⟨i, j, hij, hbad⟩ := h
    have hthird : ∀ a b : Fin 3, a ≠ b → ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide
    obtain ⟨k, hki, hkj⟩ := hthird i j hij
    let r : Fin 3 → Fin 3 := ![i, j, k]
    have hr : Function.Injective r := by
      intro u v e
      fin_cases u <;> fin_cases v <;> simp_all [r, Ne.symm hij, Ne.symm hki, Ne.symm hkj]
    let q : Fin 3 × Fin 2 ↪ V :=
      ⟨(fun t => p (r t.1, t.2)), by
        intro x y he
        have ee := p.injective he
        rcases Prod.mk.inj ee with ⟨e₁, e₂⟩
        exact Prod.ext (hr e₁) e₂⟩
    have hcross (u v : Fin 2) : Gᶜ.Adj (q (0, u)) (q (1, v)) :=
      (G.compl_adj _ _).mpr ⟨fun he => (by
        have e := congrArg Prod.fst (q.injective he)
        exact (by decide : (0 : Fin 3) ≠ 1) e), by
      change ¬G.Adj (p (i, u)) (p (j, v))
      exact hbad u v⟩
    have hout0 (u : Fin 2) (w : V) (hw : ∀ a b, a ≠ 2 → q (a, b) ≠ w) :
        G.Adj (q (0, u)) w :=
      saturated_adj G hc (fun he => (by
          have e := congrArg Prod.snd (q.injective he)
          exact (by decide : (0 : Fin 2) ≠ 1) e))
        (hcross u 0) (hcross u 1) (hw 0 u (by decide)) (hw 1 0 (by decide)) (hw 1 1 (by decide))
    have hout1 (u : Fin 2) (w : V) (hw : ∀ a b, a ≠ 2 → q (a, b) ≠ w) :
        G.Adj (q (1, u)) w :=
      saturated_adj G hc (fun he => (by
          have e := congrArg Prod.snd (q.injective he)
          exact (by decide : (0 : Fin 2) ≠ 1) e))
        (hcross 0 u).symm (hcross 1 u).symm (hw 1 u (by decide))
        (hw 0 0 (by decide)) (hw 0 1 (by decide))
    have hthird_out (t : Fin 2) (a : Fin 3) (b : Fin 2) (ha : a ≠ 2) :
        q (a, b) ≠ q (2, t) := fun e => ha (congrArg Prod.fst (q.injective e))
    have hsingle_out (i : Fin 3) (a : Fin 3) (b : Fin 2) (_ : a ≠ 2) :
        q (a, b) ≠ s i := (hd i (r a, b)).symm
    let P : Fin 3 × Fin 2 ↪ V := shuffle.trans q
    have h01 : ∃ t u, G.Adj (P (0, t)) (P (1, u)) :=
      ⟨0, 1, hout0 0 (q (2, 1)) (hthird_out 1)⟩
    have h02 : ∃ t u, G.Adj (P (0, t)) (P (2, u)) :=
      ⟨1, 0, (hout1 0 (q (2, 0)) (hthird_out 0)).symm⟩
    have h12 : ∃ t u, G.Adj (P (1, t)) (P (2, u)) :=
      ⟨1, 0, (hout1 0 (q (2, 1)) (hthird_out 1)).symm⟩
    have swap (a b : Fin 3) (h : ∃ t u, G.Adj (P (a, t)) (P (b, u))) :
        ∃ t u, G.Adj (P (b, t)) (P (a, u)) := by
      obtain ⟨t, u, hh⟩ := h
      exact ⟨u, t, hh.symm⟩
    refine minor_of_pairs G s P (fun a b => hd a (r (shuffle b).1, (shuffle b).2)) hs ?_ ?_ ?_
    · intro a
      fin_cases a
      · exact hout0 0 (q (2, 0)) (hthird_out 0)
      · exact hout0 1 (q (2, 1)) (hthird_out 1)
      · exact hp (r 1)
    · intro a b
      fin_cases b
      · exact ⟨0, (hout0 0 (s a) (hsingle_out a)).symm⟩
      · exact ⟨0, (hout0 1 (s a) (hsingle_out a)).symm⟩
      · exact ⟨0, (hout1 0 (s a) (hsingle_out a)).symm⟩
    · intro a b hab
      fin_cases a <;> fin_cases b <;>
        first
        | exact (hab rfl).elim
        | exact h01
        | exact h02
        | exact h12
        | exact swap 0 1 h01
        | exact swap 0 2 h02
        | exact swap 1 2 h12

end JorgensenRepair

namespace JorgensenNine

open SimpleGraph

private def label : Fin 3 × Fin 2 ↪ Fin 6 :=
  ⟨fun x => ![![0, 1], ![2, 3], ![4, 5]] x.1 x.2, by decide⟩

theorem minor_of_degree_nine {V : Type*} [Fintype V] [DecidableEq V]
    (hCases : ∀ g : Fin 15 → Bool, JorgensenMatching.dense g = true →
      JorgensenMatching.matchExists g = true)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : Fintype.card V = 9) (hdeg : ∀ v, 6 ≤ G.degree v) :
    JorgensenRepair.HasK6 G := by
  classical
  have hD (x : V) : (Gᶜ.neighborFinset x).card ≤ 2 := by
    have hc := card_closed_nonNeighbors G x
    rw [Finset.card_insert_of_notMem (Gᶜ.notMem_neighborFinset_self x), hcard] at hc
    have hv := hdeg x
    omega
  obtain ⟨a, b, c, hab, hac, hbc⟩ := triangle_of_degree_nine G hcard hdeg
  let s : Fin 3 ↪ V := ⟨![a,b,c], by
    intro i j h
    fin_cases i <;> fin_cases j <;>
      simp_all [hab.ne, hab.ne.symm, hac.ne, hac.ne.symm, hbc.ne, hbc.ne.symm]⟩
  have hs (i j : Fin 3) (h : i ≠ j) : G.Adj (s i) (s j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact (h rfl).elim | exact hab | exact hac | exact hbc |
        exact hab.symm | exact hac.symm | exact hbc.symm
  let S := (Finset.univ : Finset (Fin 3)).map s
  have hsMem (i : Fin 3) : s i ∈ S :=
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have hScard : S.card = 3 := by simp [S]
  have hR : Fintype.card {v // v ∉ S} = 6 := by
    have h := Fintype.card_coe Sᶜ
    simpa [Finset.card_compl, hcard, hScard] using h
  let e : Fin 6 ≃ {v // v ∉ S} := (Fintype.equivFinOfCardEq hR).symm
  let F := allowed Gᶜ S
  let FFin := F.comap e
  have hF (v : {v // v ∉ S}) : 3 ≤ F.degree v := allowed_min_degree Gᶜ S hD hR v
  have hFin (i : Fin 6) : 3 ≤ FFin.degree i := by
    have hSet : (FFin.neighborFinset i).map e.toEmbedding = F.neighborFinset (e i) := by
      ext w
      obtain ⟨j, rfl⟩ := e.surjective w
      simp [FFin, SimpleGraph.mem_neighborFinset]
    have hValue := hF (e i)
    rw [← F.card_neighborFinset_eq_degree, ← hSet, Finset.card_map,
      FFin.card_neighborFinset_eq_degree] at hValue
    exact hValue
  obtain ⟨q, hq0, hq1, hq2⟩ := JorgensenMatching.matching_on_six hCases FFin hFin
  let z (j : Fin 3 × Fin 2) := e (q (label j))
  let p : Fin 3 × Fin 2 ↪ V := ⟨fun j => (z j).val, by
    intro i j hh
    exact label.injective (q.injective (e.injective (Subtype.ext hh)))⟩
  have hdis (i : Fin 3) (j : Fin 3 × Fin 2) : s i ≠ p j := by
    intro h
    have hh : s i = (z j).val := h
    exact (z j).property (hh ▸ hsMem i)
  have hw (i : Fin 3) : F.Adj (z (i, 0)) (z (i, 1)) := by
    fin_cases i
    · exact hq0
    · exact hq1
    · exact hq2
  have hp (i : Fin 3) : G.Adj (p (i, 0)) (p (i, 1)) := by
    have hn : p (i, 0) ≠ p (i, 1) := fun e =>
      (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd (p.injective e))
    have hh : ¬Gᶜ.Adj (p (i, 0)) (p (i, 1)) := (hw i).2.1
    by_contra h
    exact hh ((G.compl_adj _ _).mpr ⟨hn, h⟩)
  have hSight (i j : Fin 3) : ∃ t : Fin 2, G.Adj (s i) (p (j, t)) := by
    by_cases h0 : G.Adj (s i) (p (j, 0))
    · exact ⟨0, h0⟩
    · by_cases h1 : G.Adj (s i) (p (j, 1))
      · exact ⟨1, h1⟩
      · exact False.elim ((hw j).2.2 (s i) (hsMem i)
          ⟨(G.compl_adj _ _).mpr ⟨(hdis i (j, 0)).symm, fun h => h0 h.symm⟩,
            (G.compl_adj _ _).mpr ⟨(hdis i (j, 1)).symm, fun h => h1 h.symm⟩⟩)
  exact JorgensenRepair.repair_pairs G hD s p hdis hs hp hSight

end JorgensenNine


open OMA.S_opg_jorgensens_conjecture

/-- The remaining small orders, including the published order-thirteen case. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    10 ≤ Fintype.card V → Fintype.card V ≤ 13 →
    IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

/-- Orders at least fourteen. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    14 ≤ Fintype.card V → IsKConnected G 6 → ¬ HasK6Minor G → IsApex G

theorem main : H1 → H2 → OMA.R_opg_jorgensens_conjecture_R1.H2 := by
  classical
  intro h1 h2 V _ G hcard hconn hno
  by_cases h9 : Fintype.card V = 9
  · have hdeg (v : V) : 6 ≤ G.degree v :=
      OMA.R_opg_jorgensens_conjecture_R1.isKConnected_le_degree G hconn v
    exact False.elim (hno (JorgensenNine.minor_of_degree_nine
      JorgensenMatching.matching_cases G h9 hdeg))
  · by_cases hs : Fintype.card V ≤ 13
    · exact h1 V G (by omega) hs hconn hno
    · exact h2 V G (by omega) hconn hno

end OMA.R_opg_jorgensens_conjecture_R1_H2_R1

