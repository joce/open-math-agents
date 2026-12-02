import OMAStatements.S_mo_514640

/-!
A ten-word witness gives the upper bound. To prove minimality, it
suffices to rule out nine-query families. A smaller resolving set can
be enlarged to nine distinct words and then indexed by Fin 9.
-/

namespace OMA.R_mo_514640_R1

open OMA.S_mo_514640

/-- Upper bound from a resolving set of ten words. -/
def H1 : Prop := ∃ S : Finset Word, S.card = 10 ∧ Resolves S

/-- Lower bound from the impossibility of resolving by nine queries. -/
def H2 : Prop := ∀ q : Fin 9 → Word,
  ¬ Function.Injective (fun x : Word => fun i => hammingDist x (q i))

private theorem pad (S : Finset Word) (hc : S.card ≤ 9) (hs : Resolves S) :
    ∃ q : Fin 9 → Word, Function.Injective (fun x : Word => fun i => hammingDist x (q i)) := by
  classical
  let rest := Finset.univ \ S
  have hcard : 9 - S.card ≤ rest.card := by
    have he := Finset.card_add_card_compl S
    change S.card + rest.card = Fintype.card Word at he
    simp at he
    omega
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq hcard
  let U := S ∪ T
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun x hxS hxT =>
    (Finset.mem_sdiff.mp (hT hxT)).2 hxS
  have hU : U.card = 9 := by
    change (S ∪ T).card = 9
    rw [Finset.card_union_of_disjoint hd, hTc]
    omega
  let e : U ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hU)
  refine ⟨fun r => (e.symm r).val, ?_⟩
  intro x y h
  apply hs
  funext s
  let u : U := ⟨s.val, Finset.mem_union_left T s.property⟩
  simpa [u] using congrFun h (e u)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514640.main := by
  intro upper lower
  refine ⟨upper, ?_⟩
  rintro k ⟨S, hcard, hresolves⟩
  by_contra hlt
  obtain ⟨q, hq⟩ := pad S (by omega) hresolves
  exact lower q hq

end OMA.R_mo_514640_R1
