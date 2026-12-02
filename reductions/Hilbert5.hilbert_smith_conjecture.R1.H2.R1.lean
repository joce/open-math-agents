import OMAReductions.R_Hilbert5_hilbert_smith_conjecture_R1

/-!
# Local and global steps in Newman's theorem

A nontrivial finite subgroup contains a prime-order element by Cauchy's
theorem. The local Newman theorem gives a nonempty open patch fixed by
every prime-order action whose powers lie in a common compact-open
neighborhood of the identity. Newman's second theorem then propagates this
fixed patch to all of a connected manifold.

Sources: M. H. A. Newman, DOI 10.1093/qmath/os-2.1.1-a, and T. Tao,
Hilbert's Fifth Problem and Related Topics, Theorems 2.7.4 and 2.7.5.
Credit: @joce
-/

namespace OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H2_R1

/-- The local small-orbit assertion, with a fixed open patch inside a chart. -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
      ∃ (U : Set C(X, X)) (V : Set X),
        IsOpen U ∧ ContinuousMap.id X ∈ U ∧ IsOpen V ∧ V.Nonempty ∧
        ∀ e : Equiv.Perm X, (orderOf e).Prime →
          (∀ k < orderOf e, ∃ c : C(X, X), (c : X → X) = ((e ^ k : Equiv.Perm X) : X → X) ∧ c ∈ U) →
          ∀ x ∈ V, e x = x

/-- Newman's second theorem for a prime-order continuous permutation. -/
def H2 : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) X],
      ∀ e : Equiv.Perm X, (orderOf e).Prime → Continuous (e : X → X) →
        ∀ V : Set X, IsOpen V → V.Nonempty → (∀ x ∈ V, e x = x) → e = 1

theorem main : H1 → H2 → OMA.R_Hilbert5_hilbert_smith_conjecture_R1.H2 := by
  intro localFixed globalFixed n hn X tX hausdorff connected charts
  obtain ⟨U, V, hU, hid, hV, hne, hfixed⟩ := localFixed n hn X
  refine ⟨U, hU, hid, ?_⟩
  intro F hfin hall
  classical
  let : Finite F := hfin
  let : Fintype F := Fintype.ofFinite F
  by_contra hF
  have hcard : Fintype.card F ≠ 1 := by
    intro heq
    let : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp heq.le
    apply hF
    apply le_antisymm ?_ bot_le
    intro e he
    have hu : (⟨e,he⟩ : F) = 1 := Subsingleton.elim _ _
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val hu)
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hcard
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card p hpdvd
  let e : Equiv.Perm X := u.val
  have horder : orderOf e = p := (Subgroup.orderOf_coe u).trans hu
  have heprime : (orderOf e).Prime := horder.symm ▸ hp
  have hecont : Continuous (e : X → X) := by
    obtain ⟨c, hc, _⟩ := hall e u.prop
    rw [← hc]
    exact c.continuous
  have hfix : ∀ x ∈ V, e x = x :=
    hfixed e heprime (fun k _ => hall (e^k) (F.pow_mem u.prop k))
  have he := globalFixed n hn X e heprime hecont V hV hne hfix
  rw [he, orderOf_one] at heprime
  exact Nat.not_prime_one heprime

end OMA.R_Hilbert5_hilbert_smith_conjecture_R1_H2_R1
