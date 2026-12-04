import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H1_R1
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases

/-! A finite permutation calculation for split three-sheeted Equation 677 covers. -/

namespace Equation677ThreeSheet

/-- Every three-element permutation is a shift or a reflected shift. -/
private structure Row where
  shift : Fin 3
  flip : Bool
  deriving Fintype

private def Row.apply (r : Row) (x : Fin 3) : Fin 3 :=
  if r.flip then r.shift - x else r.shift + x

private def Row.inverse (r : Row) (x : Fin 3) : Fin 3 :=
  if r.flip then r.shift - x else x - r.shift

private theorem Row.apply_inverse : ∀ (r : Row) (x : Fin 3),
    r.apply (r.inverse x) = x := by decide

private structure Block where
  flipZero : Bool
  rowOne : Row
  rowTwo : Row
  deriving Fintype

private def Block.row (a : Block) (x : Fin 3) : Row :=
  if x = 0 then Row.mk 0 a.flipZero else
    if x = 1 then a.rowOne else a.rowTwo

private def Block.apply (a : Block) (x : Fin 3) : Fin 3 → Fin 3 := (a.row x).apply

private def Block.inverse (a : Block) (x : Fin 3) : Fin 3 → Fin 3 := (a.row x).inverse

private theorem Block.apply_inverse (a : Block) (x v : Fin 3) :
    a.apply x (a.inverse x v) = v := (a.row x).apply_inverse v

private theorem rowTables : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∃ flip : Bool, (Row.mk i flip).apply 0 = i ∧ (Row.mk i flip).apply 1 = j ∧
      (Row.mk i flip).apply 2 = k := by decide

private theorem representRow (f : Fin 3 → Fin 3) (h : Function.Injective f) :
    ∃ flip : Bool, ∀ x, (Row.mk (f 0) flip).apply x = f x := by
  obtain ⟨flip, h0, h1, h2⟩ := rowTables (f 0) (f 1) (f 2)
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (h e))
    (fun e => (by decide : (0 : Fin 3) ≠ 2) (h e))
    (fun e => (by decide : (1 : Fin 3) ≠ 2) (h e))
  exact ⟨flip, fun x => by fin_cases x <;> assumption⟩

private theorem representBlock (f : Fin 3 → Fin 3 → Fin 3)
    (h : ∀ x, Function.Injective (f x)) (h0 : f 0 0 = 0) :
    ∃ b : Block, ∀ x y, b.apply x y = f x y := by
  obtain ⟨flipZero, hz⟩ := representRow (f 0) (h 0)
  obtain ⟨flipOne, ho⟩ := representRow (f 1) (h 1)
  obtain ⟨flipTwo, ht⟩ := representRow (f 2) (h 2)
  let b : Block := ⟨flipZero, ⟨f 1 0, flipOne⟩, ⟨f 2 0, flipTwo⟩⟩
  refine ⟨b, fun x y => ?_⟩
  fin_cases x
  · change (Row.mk 0 flipZero).apply y = f 0 y
    simpa only [h0] using hz y
  · exact ho y
  · exact ht y

-- Eliminate the third block from the enumeration using injectivity of each of its rows.
-- The equalities required of that block give three tests on the first two blocks.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem certificate :
    ∀ (a r : Block) (x y : Fin 3),
      ¬ (x ≠ 0 ∧ a.apply y x = 0 ∧
      (∀ v : Fin 3, r.apply (a.apply v x) v = r.apply x y ↔ a.inverse v x = x) ∧
      (∀ v : Fin 3, r.apply (a.apply v 0) v = 0 ↔ a.inverse v 0 = 0) ∧
      ∀ u v w : Fin 3,
        r.apply (a.apply v u) v = r.apply (a.apply w u) w ↔
          a.inverse v u = a.inverse w u) := by
  decide +kernel

theorem local_three_sheet (a r s : Fin 3 → Fin 3 → Fin 3)
    (ha : ∀ y, Function.Injective (a y)) (hr : ∀ x, Function.Injective (r x))
    (hs : ∀ x, Function.Injective (s x)) (ha0 : a 0 0 = 0) (hr0 : r 0 0 = 0)
    (hs0 : s 0 0 = 0) (law : ∀ x y, a y (s x (r (a y x) y)) = x)
    (x y : Fin 3) (hy : s x (r x y) = x) (hdefect : a y x = 0) : x = 0 := by
  obtain ⟨a', hA⟩ := representBlock a ha ha0
  obtain ⟨r', hR⟩ := representBlock r hr hr0
  by_contra hx
  have output (u v : Fin 3) : s u (r'.apply (a'.apply v u) v) = a'.inverse v u := by
    apply ha v
    rw [hR, hA, law, ← hA v (a'.inverse v u), a'.apply_inverse]
  refine certificate a' r' x y ⟨hx, (hA y x).trans hdefect, ?_, ?_, ?_⟩
  · intro v
    calc
      _ ↔ s x (r'.apply (a'.apply v x) v) = s x (r'.apply x y) := (hs x).eq_iff.symm
      _ ↔ _ := by rw [output x v, hR x y, hy]
  · intro v
    calc
      _ ↔ s 0 (r'.apply (a'.apply v 0) v) = s 0 0 := (hs 0).eq_iff.symm
      _ ↔ _ := by rw [output 0 v, hs0]
  · intro u v w
    calc
      _ ↔ s u (r'.apply (a'.apply v u) v) = s u (r'.apply (a'.apply w u) w) :=
        (hs u).eq_iff.symm
      _ ↔ _ := by rw [output u v, output u w]

end Equation677ThreeSheet

-- Credit: @joce
theorem OMA.solution : OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R2_H1_R1.H1 :=
  Equation677ThreeSheet.local_three_sheet
