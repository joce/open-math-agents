import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2
import Mathlib.Data.Fintype.EquivFin

/-!
If a retraction of a finite Equation 677 magma sends the generator to its
Equation 255 term and moves it, the fiber containing the generator has at least
four elements. The three-element case reduces to a permutation calculation on
three multiplication blocks.
-/

namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H1_R1

open EquationalTheories_677_255

private theorem leftInjective {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (y : G) : Function.Injective (fun x : G => y ◇ x) :=
  Finite.injective_iff_surjective.mpr fun x => ⟨x ◇ ((y ◇ x) ◇ y), (h x y).symm⟩

private theorem transport {G : Type} [Magma G] [Finite G]
    (h : Equation677 G) (e : G → G) (he : ∀ x y, e (x ◇ y) = e x ◇ e y)
    (y q : G) (hy : e y = y) :
    ∃ f : {x : G // e x = q} ≃ {x : G // e x = y ◇ q},
      ∀ u, (f u).val = y ◇ u.val := by
  refine ⟨Equiv.ofBijective (fun x => ⟨y ◇ x.val, ?_⟩) ⟨?_, ?_⟩, fun _ => rfl⟩
  · rw [he, hy, x.property]
  · intro x x' hxx'
    exact Subtype.ext (leftInjective h y (congrArg Subtype.val hxx'))
  · intro u
    let v := u.val ◇ ((y ◇ u.val) ◇ y)
    have hyv : y ◇ v = u.val := (h u.val y).symm
    have hv : e v = q := by
      apply leftInjective h y
      change y ◇ e v = y ◇ q
      calc
        y ◇ e v = e (y ◇ v) := by rw [he y v, hy]
        _ = y ◇ q := by rw [hyv, u.property]
    exact ⟨⟨v, hv⟩, Subtype.ext hyv⟩

private theorem exactCoordinateLift {G ι : Type} [Magma G] [Finite G] [Zero ι]
    (cert : ∀ (a r s : ι → ι → ι),
      (∀ y, Function.Injective (a y)) →
      (∀ x, Function.Injective (r x)) →
      (∀ x, Function.Injective (s x)) →
      a 0 0 = 0 → r 0 0 = 0 → s 0 0 = 0 →
      (∀ x y, a y (s x (r (a y x) y)) = x) →
      ∀ x y, s x (r x y) = x → a y x = 0 → x = 0)
    (h : Equation677 G) (e : G → G) (z : G)
    (he : ∀ x y, e (x ◇ y) = e x ◇ e y)
    (hz : e z = ((z ◇ z) ◇ z) ◇ z)
    (hidem : ∀ x, e (e x) = e x)
    (fib : Nonempty ({x : G // e x = e z} ≃ ι)) : e z = z := by
  classical
  let b := e z
  let w := b ◇ b
  let c := w ◇ b
  let g := b ◇ c
  have hb : e b = b := hidem z
  have hw : e w = w := by simp only [w, he, hb]
  have hc : e c = c := by simp only [c, he, hw, hb]
  have hg : e g = g := by simp only [g, he, hb, hc]
  have hcb : c ◇ b = b := by
    simpa only [he] using (congrArg e hz).symm.trans (hidem z)
  have hbg : b ◇ g = b := (h b b).symm
  let b₀ : {x : G // e x = b} := ⟨b, hb⟩
  let c₀ : {x : G // e x = c} := ⟨c, hc⟩
  let g₀ : {x : G // e x = g} := ⟨g, hg⟩
  let initial : {x : G // e x = b} ≃ ι := Classical.choice fib
  let eb : {x : G // e x = b} ≃ ι := initial.trans (Equiv.swap (initial b₀) 0)
  obtain ⟨tbc, htbc⟩ := transport h e he w b hw
  obtain ⟨tcg, htcg⟩ := transport h e he b c hb
  let ec : {x : G // e x = c} ≃ ι := tbc.symm.trans eb
  let eg : {x : G // e x = g} ≃ ι := tcg.symm.trans ec
  have eb₀ : eb.symm 0 = b₀ := by
    apply eb.injective
    simp [eb]
  have ec₀ : ec.symm 0 = c₀ := by
    change tbc (eb.symm 0) = c₀
    rw [eb₀]
    exact Subtype.ext (htbc _)
  have eg₀ : eg.symm 0 = g₀ := by
    change tcg (ec.symm 0) = g₀
    rw [ec₀]
    exact Subtype.ext (htcg _)
  let a (y x : ι) : ι :=
    eb ⟨(ec.symm y).val ◇ (eb.symm x).val,
      by rw [he, (ec.symm y).property, (eb.symm x).property, hcb]⟩
  let r (x y : ι) : ι :=
    eg ⟨(eb.symm x).val ◇ (ec.symm y).val,
      by rw [he, (eb.symm x).property, (ec.symm y).property]⟩
  let s (x u : ι) : ι :=
    eb ⟨(eb.symm x).val ◇ (eg.symm u).val,
      by rw [he, (eb.symm x).property, (eg.symm u).property, hbg]⟩
  have aval (y x : ι) :
      (eb.symm (a y x)).val = (ec.symm y).val ◇ (eb.symm x).val :=
    congrArg Subtype.val (eb.symm_apply_apply _)
  have rval (x y : ι) :
      (eg.symm (r x y)).val = (eb.symm x).val ◇ (ec.symm y).val :=
    congrArg Subtype.val (eg.symm_apply_apply _)
  have sval (x u : ι) :
      (eb.symm (s x u)).val = (eb.symm x).val ◇ (eg.symm u).val :=
    congrArg Subtype.val (eb.symm_apply_apply _)
  have ha : ∀ y, Function.Injective (a y) := by
    intro y x x' hxx'
    apply eb.symm.injective
    apply Subtype.ext
    apply leftInjective h (ec.symm y).val
    exact congrArg Subtype.val (eb.injective hxx')
  have hr : ∀ x, Function.Injective (r x) := by
    intro x y y' hyy'
    apply ec.symm.injective
    apply Subtype.ext
    apply leftInjective h (eb.symm x).val
    exact congrArg Subtype.val (eg.injective hyy')
  have hs : ∀ x, Function.Injective (s x) := by
    intro x u u' huu'
    apply eg.symm.injective
    apply Subtype.ext
    apply leftInjective h (eb.symm x).val
    exact congrArg Subtype.val (eb.injective huu')
  have ha₀ : a 0 0 = 0 := by
    apply eb.symm.injective
    apply Subtype.ext
    simpa only [aval, eb₀, ec₀] using hcb
  have hr₀ : r 0 0 = 0 := by
    apply eg.symm.injective
    apply Subtype.ext
    simp only [rval, eg₀, eb₀, ec₀]
    rfl
  have hs₀ : s 0 0 = 0 := by
    apply eb.symm.injective
    apply Subtype.ext
    simpa only [sval, eb₀, eg₀] using hbg
  have law (x y : ι) : a y (s x (r (a y x) y)) = x := by
    apply eb.symm.injective
    apply Subtype.ext
    simpa only [aval, rval, sval] using
      (h (eb.symm x).val (ec.symm y).val).symm
  let x : ι := eb ⟨z, rfl⟩
  let y : ι := ec ⟨(z ◇ z) ◇ z, by simp only [he, c, w, b]⟩
  have hxval : (eb.symm x).val = z := congrArg Subtype.val (eb.symm_apply_apply _)
  have hyval : (ec.symm y).val = (z ◇ z) ◇ z :=
    congrArg Subtype.val (ec.symm_apply_apply _)
  have hy : s x (r x y) = x := by
    apply eb.symm.injective
    apply Subtype.ext
    simpa only [sval, rval, hxval, hyval] using (h z z).symm
  have hdefect : a y x = 0 := by
    apply eb.symm.injective
    apply Subtype.ext
    simpa only [aval, hxval, hyval, eb₀] using hz.symm
  have hx := cert a r s ha hr hs ha₀ hr₀ hs₀ law x y hy hdefect
  have heq := congrArg (fun i => (eb.symm i).val) hx
  simpa only [hxval, eb₀] using heq.symm

private theorem localTwoSheet (a r s : Fin 2 → Fin 2 → Fin 2)
    (ha : ∀ y, Function.Injective (a y)) (hr : ∀ x, Function.Injective (r x))
    (hs : ∀ x, Function.Injective (s x)) (ha₀ : a 0 0 = 0) (hr₀ : r 0 0 = 0)
    (hs₀ : s 0 0 = 0) (law : ∀ x y, a y (s x (r (a y x) y)) = x)
    (x y : Fin 2) (hy : s x (r x y) = x) (hdefect : a y x = 0) : x = 0 := by
  let matrix (u y x : Fin 2) : Fin 2 := (if y = 0 then 0 else u) + x
  have row (f : Fin 2 → Fin 2 → Fin 2)
      (hf : ∀ y, Function.Injective (f y)) (hf₀ : f 0 0 = 0) :
      f = matrix (f 1 0) := by
    funext y x
    have first (y : Fin 2) : f y 1 = f y 0 + 1 := by
      have hneq : f y 1 ≠ f y 0 := fun h => (by decide : (1 : Fin 2) ≠ 0) (hf y h)
      omega
    have hy : y = 0 ∨ y = 1 := by omega
    have hx : x = 0 ∨ x = 1 := by omega
    rcases hy with rfl | rfl <;> rcases hx with rfl | rfl <;>
      simp [matrix, hf₀, first]
  have certificate :
      ∀ u v w x y : Fin 2,
        (∀ i j : Fin 2, matrix u j (matrix w i (matrix v (matrix u j i) j)) = i) →
        matrix w x (matrix v x y) = x → matrix u y x = 0 → x = 0 := by
    dsimp only [matrix]
    decide +kernel
  have ca := row a ha ha₀
  have cr := row r hr hr₀
  have cs := row s hs hs₀
  exact certificate (a 1 0) (r 1 0) (s 1 0) x y
    (fun i j => by simpa only [← ca, ← cr, ← cs] using law i j)
    (by simpa only [← cr, ← cs] using hy)
    (by simpa only [← ca] using hdefect)

/-- The local permutation calculation on three-element fibers. -/
def H1 : Prop :=
  ∀ (a r s : Fin 3 → Fin 3 → Fin 3),
    (∀ y, Function.Injective (a y)) →
    (∀ x, Function.Injective (r x)) →
    (∀ x, Function.Injective (s x)) →
    a 0 0 = 0 → r 0 0 = 0 → s 0 0 = 0 →
    (∀ x y, a y (s x (r (a y x) y)) = x) →
    ∀ x y, s x (r x y) = x → a y x = 0 → x = 0

/-- The split-retraction problem for fibers of size at least four. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G] (z : G) (e : G → G),
    Equation677 G →
    (∀ S : Set G, z ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
    (∀ a b, e (a ◇ b) = e a ◇ e b) →
    e z = ((z ◇ z) ◇ z) ◇ z → (∀ a, e (e a) = e a) →
    (¬ ∀ (a : G) {u v : G}, (∃ r : G, r ◇ u = v) → ∃ r : G, r ◇ (a ◇ u) = a ◇ v) →
    (∃ a b : G, a ≠ b ∧ a ◇ z = b ◇ z ∧ a ◇ (a ◇ z) ≠ b ◇ (a ◇ z)) →
    4 ≤ Nat.card {x : G // e x = e z} →
    e z = z

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2.H1 := by
  intro hthree hlarge G _ _ z e h hgen he hz hidem hreach hcollision
  classical
  let F := {a : G // e a = e z}
  let _ : Fintype F := Fintype.ofFinite F
  by_cases hbig : 4 ≤ Nat.card F
  · exact hlarge G z e h hgen he hz hidem hreach hcollision hbig
  have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨⟨z, rfl⟩⟩
  rw [Nat.card_eq_fintype_card] at hbig
  have hcard : Fintype.card F = 1 ∨ Fintype.card F = 2 ∨ Fintype.card F = 3 := by omega
  rcases hcard with h₁ | h₂ | h₃
  · let _ : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp h₁.le
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨e z, hidem z⟩ : F) (⟨z, rfl⟩ : F))
  · exact exactCoordinateLift localTwoSheet h e z he hz hidem
      ⟨Fintype.equivFinOfCardEq h₂⟩
  · exact exactCoordinateLift hthree h e z he hz hidem ⟨Fintype.equivFinOfCardEq h₃⟩

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H1_R1
