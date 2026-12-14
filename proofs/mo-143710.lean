import OMAStatements.S_mo_143710
import Mathlib

/-!
Proof of mo-143710 (Elser's conjecture: `f_k(G) ≥ 0` for connected `G` and `k ≥ 1`).

Outline. Write `E S` for the edges of `G` inside a vertex set `S`, and `b S` for the signed
count `∑ (-1)^|F|` over the edge sets `F ⊆ E S` that connect `S`.

1. `ident1`: for `r ∈ W`, `∑ b (W \ K) = [E W = ∅]`, the sum over independent `K ⊆ W \ {r}`.
   Sort every `F ⊆ E W` by the set `K` of vertices of `W` it does not join to `r`; then `F`
   splits into a connecting edge set on `W \ K` and a free edge set on `K`, and the free part
   sums to `[E K = ∅]`.
2. `M r W U` is the signed sum of `β (W \ I) = ± b (W \ I)` over independent `I ⊆ W` avoiding
   `r` and `U`. `M_step` removes one vertex `x` of `U`:
   `M r W U = M r W (U \ {x}) + M r (W \ {x}) (U ∪ N(x))`, and `M_base` (from `ident1`) gives
   the value when `U` has no vertex of `W` other than `r`. `M_nonneg` follows by induction.
3. `sum_cores` rewrites the sum over cores as a sum over vertex sets, and `elser` writes
   `v(C)^k` as the number of maps `Fin k → V(C)`, which turns `f_k(G)` into a sum of values
   `M (φ 0) V (range φ)`, each nonnegative.
-/

namespace Elser143710

open Finset Classical

variable {V : Type} (G : SimpleGraph V)

/-- The edges of `G` with both ends in `S`. -/
noncomputable def E (S : Finset V) : Finset (Sym2 V) :=
  S.sym2.filter (fun e => e ∈ G.edgeSet)

theorem mk_mem_E {S : Finset V} {a b : V} : s(a, b) ∈ E G S ↔ a ∈ S ∧ b ∈ S ∧ G.Adj a b := by
  simp [E, and_assoc]

theorem E_mono {S T : Finset V} (h : S ⊆ T) : E G S ⊆ E G T := by
  intro e
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_E, mk_mem_E]
    exact fun ⟨ha, hb, hab⟩ => ⟨h ha, h hb, hab⟩

theorem E_disj {S T : Finset V} (h : Disjoint S T) {e : Sym2 V} (h1 : e ∈ E G S)
    (h2 : e ∈ E G T) : False := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [mk_mem_E] at h1 h2
    exact Finset.disjoint_left.mp h h1.1 h2.1

/-- The graph on `V` whose edges are the non-diagonal members of `F`. -/
def gr (F : Finset (Sym2 V)) : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V))

theorem gr_adj {F : Finset (Sym2 V)} {a b : V} : (gr F).Adj a b ↔ s(a, b) ∈ F ∧ a ≠ b := by
  simp [gr]

theorem gr_mono {F F' : Finset (Sym2 V)} (h : F ⊆ F') : gr F ≤ gr F' :=
  SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)

/-- `F` joins any two vertices of `S`. -/
def Conn (S : Finset V) (F : Finset (Sym2 V)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, (gr F).Reachable u v

/-- Signed count of the edge sets inside `S` that connect `S`. -/
noncomputable def b (S : Finset V) : ℤ :=
  ∑ F ∈ (E G S).powerset.filter (Conn S), (-1) ^ F.card

theorem walk_restrict {F F' : Finset (Sym2 V)} {S : Finset V}
    (h : ∀ a b, s(a, b) ∈ F → a ∈ S → s(a, b) ∈ F' ∧ b ∈ S) :
    ∀ {x y : V}, (gr F).Walk x y → x ∈ S → (gr F').Reachable x y ∧ y ∈ S := by
  intro x y p
  induction p with
  | nil => exact fun hx => ⟨SimpleGraph.Reachable.refl _, hx⟩
  | cons hadj p ih =>
    intro hx
    obtain ⟨h1, hne⟩ := gr_adj.mp hadj
    obtain ⟨h2, hz⟩ := h _ _ h1 hx
    obtain ⟨h3, hy⟩ := ih hz
    exact ⟨(SimpleGraph.Adj.reachable (gr_adj.mpr ⟨h2, hne⟩)).trans h3, hy⟩

/-- The vertices of `W` that `F` does not join to `r`. -/
noncomputable def nonreach (r : V) (W : Finset V) (F : Finset (Sym2 V)) : Finset V :=
  W.filter (fun v => ¬ (gr F).Reachable r v)

theorem fiber_split {r : V} {W K : Finset V} {F : Finset (Sym2 V)} (hFW : F ⊆ E G W)
    (hnr : nonreach r W F = K) : F ∩ E G (W \ K) ∪ F ∩ E G K = F := by
  have hS : ∀ v, v ∈ W \ K ↔ v ∈ W ∧ (gr F).Reachable r v := by
    intro v
    rw [← hnr, nonreach, Finset.mem_sdiff, Finset.mem_filter]
    tauto
  rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left]
  intro e he
  have heW := hFW he
  induction e using Sym2.ind with
  | _ a c =>
    have hE := (mk_mem_E G).mp heW
    have hadj : (gr F).Adj a c := gr_adj.mpr ⟨he, hE.2.2.ne⟩
    rw [Finset.mem_union, mk_mem_E, mk_mem_E]
    by_cases ha : a ∈ W \ K
    · left
      refine ⟨ha, ?_, hE.2.2⟩
      rw [hS] at ha ⊢
      exact ⟨hE.2.1, ha.2.trans hadj.reachable⟩
    · right
      have hc : c ∉ W \ K := by
        intro hc
        apply ha
        rw [hS] at hc ⊢
        exact ⟨hE.1, hc.2.trans hadj.symm.reachable⟩
      rw [Finset.mem_sdiff] at ha hc
      exact ⟨by tauto, by tauto, hE.2.2⟩

theorem fiber_sum {r : V} {W K : Finset V} (hr : r ∈ W) (hK : K ⊆ W.erase r) :
    ∑ F ∈ (E G W).powerset with nonreach r W F = K, ((-1 : ℤ)) ^ F.card
      = b G (W \ K) * (if E G K = ∅ then 1 else 0) := by
  have hKW : K ⊆ W := hK.trans (Finset.erase_subset _ _)
  have hrK : r ∉ K := fun h => (Finset.mem_erase.mp (hK h)).1 rfl
  have hrS : r ∈ W \ K := Finset.mem_sdiff.mpr ⟨hr, hrK⟩
  have hdisj : Disjoint (W \ K) K := Finset.sdiff_disjoint
  rw [← Finset.sum_powerset_neg_one_pow_card, b, Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun F => (F ∩ E G (W \ K), F ∩ E G K)) (fun p => p.1 ∪ p.2)
    ?_ ?_ ?_ ?_ ?_
  · -- forward map lands in the product
    intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hF
    obtain ⟨hFW, hnr⟩ := hF
    have hS : ∀ v, v ∈ W \ K ↔ v ∈ W ∧ (gr F).Reachable r v := by
      intro v
      rw [← hnr, nonreach, Finset.mem_sdiff, Finset.mem_filter]
      tauto
    have hstep : ∀ a b, s(a, b) ∈ F → a ∈ W \ K → s(a, b) ∈ F ∩ E G (W \ K) ∧ b ∈ W \ K := by
      intro a b hab ha
      have hE := (mk_mem_E G).mp (hFW hab)
      have hb : b ∈ W \ K := by
        rw [hS] at ha ⊢
        exact ⟨hE.2.1, ha.2.trans (SimpleGraph.Adj.reachable (gr_adj.mpr ⟨hab, hE.2.2.ne⟩))⟩
      exact ⟨Finset.mem_inter.mpr ⟨hab, (mk_mem_E G).mpr ⟨ha, hb, hE.2.2⟩⟩, hb⟩
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset]
    refine ⟨⟨Finset.inter_subset_right, ?_⟩, Finset.inter_subset_right⟩
    intro u hu v hv
    have hu' := ((hS u).mp hu).2
    have hv' := ((hS v).mp hv).2
    obtain ⟨pu⟩ := hu'
    obtain ⟨pv⟩ := hv'
    exact ((walk_restrict hstep pu hrS).1).symm.trans (walk_restrict hstep pv hrS).1
  · -- backward map lands in the fiber
    intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
    obtain ⟨⟨h1, hc⟩, h2⟩ := hp
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.union_subset (h1.trans (E_mono G Finset.sdiff_subset))
      (h2.trans (E_mono G hKW)), ?_⟩
    have hstep : ∀ a b, s(a, b) ∈ p.1 ∪ p.2 → a ∈ W \ K →
        s(a, b) ∈ p.1 ∪ p.2 ∧ b ∈ W \ K := by
      intro a b hab ha
      refine ⟨hab, ?_⟩
      rcases Finset.mem_union.mp hab with h | h
      · exact ((mk_mem_E G).mp (h1 h)).2.1
      · exact absurd ((mk_mem_E G).mp (h2 h)).1 (Finset.mem_sdiff.mp ha).2
    ext v
    rw [nonreach, Finset.mem_filter]
    constructor
    · rintro ⟨hvW, hnv⟩
      by_contra hvK
      exact hnv ((hc r hrS v (Finset.mem_sdiff.mpr ⟨hvW, hvK⟩)).mono
        (gr_mono Finset.subset_union_left))
    · intro hvK
      refine ⟨hKW hvK, ?_⟩
      rintro ⟨q⟩
      exact (Finset.mem_sdiff.mp (walk_restrict hstep q hrS).2).2 hvK
  · -- left inverse
    intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hF
    exact fiber_split G hF.1 hF.2
  · -- right inverse
    intro p hp
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powerset] at hp
    obtain ⟨⟨h1, _⟩, h2⟩ := hp
    refine Prod.ext ?_ ?_
    · show (p.1 ∪ p.2) ∩ E G (W \ K) = p.1
      ext e
      rw [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, he⟩
        · exact h
        · exact (E_disj G hdisj he (h2 h)).elim
      · exact fun h => ⟨Or.inl h, h1 h⟩
    · show (p.1 ∪ p.2) ∩ E G K = p.2
      ext e
      rw [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h | h, he⟩
        · exact (E_disj G hdisj (h1 h) he).elim
        · exact h
      · exact fun h => ⟨Or.inr h, h2 h⟩
  · -- the signs agree
    intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hF
    obtain ⟨hFW, hnr⟩ := hF
    show (-1 : ℤ) ^ F.card = (-1) ^ (F ∩ E G (W \ K)).card * (-1) ^ (F ∩ E G K).card
    rw [← pow_add, ← Finset.card_union_of_disjoint]
    · rw [fiber_split G hFW hnr]
    · rw [Finset.disjoint_left]
      intro e he1 he2
      exact E_disj G hdisj (Finset.mem_inter.mp he1).2 (Finset.mem_inter.mp he2).2

theorem ident1 {r : V} {W : Finset V} (hr : r ∈ W) :
    ∑ K ∈ (W.erase r).powerset, (if E G K = ∅ then b G (W \ K) else 0)
      = if E G W = ∅ then 1 else 0 := by
  rw [← Finset.sum_powerset_neg_one_pow_card,
    ← Finset.sum_fiberwise_of_maps_to (g := nonreach r W) (t := (W.erase r).powerset)]
  · refine Finset.sum_congr rfl fun K hK => ?_
    rw [fiber_sum G hr (Finset.mem_powerset.mp hK)]
    split_ifs <;> simp
  · intro F _
    rw [Finset.mem_powerset]
    intro v hv
    rw [nonreach, Finset.mem_filter] at hv
    rw [Finset.mem_erase]
    refine ⟨fun h => hv.2 ?_, hv.1⟩
    rw [h]

/-- `b` with the sign that makes it nonnegative. -/
noncomputable def β (S : Finset V) : ℤ := (-1) ^ (S.card + 1) * b G S

/-- Signed sum over the independent sets `I` of `W` that avoid `r` and `U`. -/
noncomputable def M (r : V) (W U : Finset V) : ℤ :=
  ∑ I ∈ (W \ insert r U).powerset, if E G I = ∅ then (-1) ^ I.card * β G (W \ I) else 0

theorem term_eq {W I : Finset V} (h : I ⊆ W) :
    (-1) ^ I.card * β G (W \ I) = (-1) ^ (W.card + 1) * b G (W \ I) := by
  have hc := Finset.card_sdiff_add_card_eq_card h
  rw [β, ← mul_assoc, ← pow_add]
  congr 2
  omega

theorem M_base {r : V} {W U : Finset V} (hr : r ∈ W) (hU : ∀ x ∈ U, x ∈ W → x = r) :
    M G r W U = (-1) ^ (W.card + 1) * (if E G W = ∅ then 1 else 0) := by
  have hA : W \ insert r U = W.erase r := by
    ext y
    rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨hy, hn⟩
      exact ⟨fun h => hn (Or.inl h), hy⟩
    · rintro ⟨hne, hy⟩
      exact ⟨hy, fun h => h.elim hne (fun h' => hne (hU y h' hy))⟩
  rw [M, hA, ← ident1 G hr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKW : K ⊆ W := (Finset.mem_powerset.mp hK).trans (Finset.erase_subset _ _)
  split_ifs
  · exact term_eq G hKW
  · simp

theorem b_isolated {r x : V} {S : Finset V} (hx : x ∈ S) (hr : r ∈ S) (hxr : x ≠ r)
    (hiso : ∀ y ∈ S, ¬ G.Adj x y) : b G S = 0 := by
  rw [b]
  apply Finset.sum_eq_zero
  intro F hF
  exfalso
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  obtain ⟨p⟩ := hF.2 x hx r hr
  cases p with
  | nil => exact hxr rfl
  | cons hadj _ =>
    have hE := (mk_mem_E G).mp (hF.1 (gr_adj.mp hadj).1)
    exact hiso _ hE.2.1 hE.2.2

theorem M_isolated {r x : V} {W U : Finset V} (hr : r ∈ W) (hx : x ∈ W) (hxr : x ≠ r)
    (hxU : x ∈ U) (hiso : ∀ y ∈ W, ¬ G.Adj x y) : M G r W U = 0 := by
  rw [M]
  apply Finset.sum_eq_zero
  intro I hI
  rw [Finset.mem_powerset] at hI
  have hxI : x ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 (Finset.mem_insert_of_mem hxU)
  have hrI : r ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 (Finset.mem_insert_self _ _)
  have hb : b G (W \ I) = 0 :=
    b_isolated G (Finset.mem_sdiff.mpr ⟨hx, hxI⟩) (Finset.mem_sdiff.mpr ⟨hr, hrI⟩) hxr
      (fun y hy => hiso y (Finset.mem_sdiff.mp hy).1)
  split_ifs
  · rw [β, hb]; simp
  · rfl

theorem M_step {r x : V} {W U : Finset V} (hx : x ∈ W) (hxr : x ≠ r) (hxU : x ∈ U) :
    M G r W U = M G r W (U.erase x) + M G r (W.erase x) (U ∪ W.filter (fun y => G.Adj x y)) := by
  set A := W \ insert r U with hA
  have hxA : x ∉ A := fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem hxU)
  have h1 : W \ insert r (U.erase x) = insert x A := by
    ext y
    simp only [hA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    by_cases hyx : y = x
    · subst hyx; tauto
    · tauto
  have h2 : (W.erase x) \ insert r (U ∪ W.filter (fun y => G.Adj x y))
      = A \ W.filter (fun y => G.Adj x y) := by
    ext y
    simp only [hA, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, Finset.mem_union]
    by_cases hyx : y = x
    · subst hyx; tauto
    · tauto
  have key : ∑ I ∈ A.powerset,
      (if E G (insert x I) = ∅ then (-1) ^ (insert x I).card * β G (W \ insert x I) else 0)
      = - M G r (W.erase x) (U ∪ W.filter (fun y => G.Adj x y)) := by
    rw [M, h2, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_subset (Finset.powerset_mono.mpr
      (Finset.sdiff_subset : A \ W.filter (fun y => G.Adj x y) ⊆ A))]
    · refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.mem_powerset] at hI
      have hxI : x ∉ I := fun h => hxA (Finset.sdiff_subset (hI h))
      have hiff : E G (insert x I) = ∅ ↔ E G I = ∅ := by
        constructor
        · intro h
          exact Finset.subset_empty.mp (h ▸ E_mono G (Finset.subset_insert x I))
        · intro h
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          induction e using Sym2.ind with
          | _ a c =>
            rw [mk_mem_E, Finset.mem_insert, Finset.mem_insert] at he
            obtain ⟨ha, hc, hac⟩ := he
            have hnot : ∀ z ∈ I, ¬ G.Adj x z := by
              intro z hz hxz
              have hz' := Finset.mem_sdiff.mp (hI hz)
              exact hz'.2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz'.1).1, hxz⟩)
            rcases ha with rfl | ha
            · rcases hc with rfl | hc
              · exact G.irrefl hac
              · exact hnot c hc hac
            · rcases hc with rfl | hc
              · exact hnot a ha hac.symm
              · have : s(a, c) ∈ E G I := (mk_mem_E G).mpr ⟨ha, hc, hac⟩
                rw [h] at this
                exact absurd this (Finset.notMem_empty _)
      have hW : W \ insert x I = (W.erase x) \ I := by
        ext y
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
        tauto
      rw [Finset.card_insert_of_notMem hxI, hW]
      by_cases hE : E G I = ∅
      · rw [if_pos (hiff.mpr hE), if_pos hE, pow_succ]
        ring
      · rw [if_neg (fun h => hE (hiff.mp h)), if_neg hE, neg_zero]
    · intro I hI hI'
      rw [Finset.mem_powerset] at hI hI'
      obtain ⟨y, hyI, hy⟩ := Finset.not_subset.mp hI'
      have hyA := hI hyI
      have hyN : y ∈ W.filter (fun y => G.Adj x y) := by
        by_contra h
        exact hy (Finset.mem_sdiff.mpr ⟨hyA, h⟩)
      rw [Finset.mem_filter] at hyN
      have : s(x, y) ∈ E G (insert x I) :=
        (mk_mem_E G).mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hyI, hyN.2⟩
      rw [if_neg (Finset.ne_empty_of_mem this)]
  have h3 : M G r W (U.erase x) = M G r W U
      - M G r (W.erase x) (U ∪ W.filter (fun y => G.Adj x y)) := by
    have hMU : M G r W U = ∑ I ∈ A.powerset,
        (if E G I = ∅ then (-1) ^ I.card * β G (W \ I) else 0) := by rw [M]
    have hMe : M G r W (U.erase x) = ∑ I ∈ (insert x A).powerset,
        (if E G I = ∅ then (-1) ^ I.card * β G (W \ I) else 0) := by rw [M, h1]
    rw [hMe, Finset.sum_powerset_insert hxA, key, hMU]
    ring
  rw [h3]
  ring

theorem M_nonneg (r : V) : ∀ (n : ℕ) (W U : Finset V), W.card * W.card + (U ∩ W).card = n →
    r ∈ W → (∀ x ∈ W, x ≠ r → x ∈ U ∨ ∃ y ∈ W, G.Adj x y) → 0 ≤ M G r W U := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W U hn hr hinv
    by_cases hex : ∃ x ∈ U ∩ W, x ≠ r
    · obtain ⟨x, hx, hxr⟩ := hex
      obtain ⟨hxU, hxW⟩ := Finset.mem_inter.mp hx
      by_cases hiso : ∃ z ∈ W, G.Adj x z
      swap
      · exact (M_isolated G hr hxW hxr hxU (fun y hy hxy => hiso ⟨y, hy, hxy⟩)).ge
      · obtain ⟨z, hzW, hxz⟩ := hiso
        rw [M_step G hxW hxr hxU]
        apply add_nonneg
        · refine ih (W.card * W.card + (U.erase x ∩ W).card) ?_ W (U.erase x) rfl hr ?_
          · have h1 : U.erase x ∩ W = (U ∩ W).erase x := Finset.erase_inter _ _ _
            have h2 := Finset.card_erase_add_one hx
            rw [h1]
            omega
          · intro y hy hyr
            rcases hinv y hy hyr with h | h
            · by_cases hyx : y = x
              · subst hyx
                exact Or.inr ⟨z, hzW, hxz⟩
              · exact Or.inl (Finset.mem_erase.mpr ⟨hyx, h⟩)
            · exact Or.inr h
        · have hc := Finset.card_erase_add_one hxW
          have hle : ((U ∪ W.filter (fun y => G.Adj x y)) ∩ W.erase x).card ≤ (W.erase x).card :=
            Finset.card_le_card Finset.inter_subset_right
          refine ih _ ?_ (W.erase x) (U ∪ W.filter (fun y => G.Adj x y)) rfl
            (Finset.mem_erase.mpr ⟨fun h => hxr h.symm, hr⟩) ?_
          · rw [← hn]
            nlinarith
          · intro y hy hyr
            obtain ⟨hyx, hyW⟩ := Finset.mem_erase.mp hy
            rcases hinv y hyW hyr with h | ⟨w, hwW, hyw⟩
            · exact Or.inl (Finset.mem_union_left _ h)
            · by_cases hwx : w = x
              · subst hwx
                exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hyW, hyw.symm⟩))
              · exact Or.inr ⟨w, Finset.mem_erase.mpr ⟨hwx, hwW⟩, hyw⟩
    · have hU : ∀ x ∈ U, x ∈ W → x = r := by
        intro x hxU hxW
        by_contra h
        exact hex ⟨x, Finset.mem_inter.mpr ⟨hxU, hxW⟩, h⟩
      rw [M_base G hr hU]
      by_cases hE : E G W = ∅
      · have hW : W = {r} := by
          ext y
          rw [Finset.mem_singleton]
          constructor
          · intro hy
            by_contra hyr
            rcases hinv y hy hyr with h | ⟨z, hz, hyz⟩
            · exact hyr (hU y h hy)
            · have : s(y, z) ∈ E G W := (mk_mem_E G).mpr ⟨hy, hz, hyz⟩
              rw [hE] at this
              exact absurd this (Finset.notMem_empty _)
          · rintro rfl
            exact hr
        rw [if_pos hE, hW]
        simp
      · rw [if_neg hE]
        simp

variable [Fintype V]

/-- The vertex set of a subgraph, as a finset. -/
noncomputable def vs (C : G.Subgraph) : Finset V := Finset.univ.filter (fun v => v ∈ C.verts)

/-- The edge set of a subgraph, as a finset. -/
noncomputable def es (C : G.Subgraph) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e ∈ C.edgeSet)

/-- The subgraph with vertex set `S` and the edges of `F` that lie inside `S`. -/
def mkSub (S : Finset V) (F : Finset (Sym2 V)) : G.Subgraph where
  verts := (S : Set V)
  Adj a c := s(a, c) ∈ F ∧ a ∈ S ∧ c ∈ S ∧ G.Adj a c
  adj_sub h := h.2.2.2
  edge_vert h := h.2.1
  symm := ⟨fun a c h => ⟨by rw [Sym2.eq_swap]; exact h.1, h.2.2.1, h.2.1, h.2.2.2.symm⟩⟩

theorem mem_vs {C : G.Subgraph} {v : V} : v ∈ vs G C ↔ v ∈ C.verts := by
  simp [vs]

theorem mk_mem_es {C : G.Subgraph} {a c : V} : s(a, c) ∈ es G C ↔ C.Adj a c := by
  simp [es]

theorem es_sub (C : G.Subgraph) : es G C ⊆ E G (vs G C) := by
  intro e he
  induction e using Sym2.ind with
  | _ a c =>
    have hadj : C.Adj a c := (mk_mem_es G).mp he
    rw [mk_mem_E, mem_vs, mem_vs]
    exact ⟨C.edge_vert hadj, C.edge_vert hadj.symm, C.adj_sub hadj⟩

theorem conn_of_connected {C : G.Subgraph} (h : C.Connected) : Conn (vs G C) (es G C) := by
  intro u hu v hv
  rw [mem_vs] at hu hv
  have hreach : C.coe.Reachable ⟨u, hu⟩ ⟨v, hv⟩ := h.coe.preconnected _ _
  let g : C.coe →g gr (es G C) :=
    ⟨fun x => x.1, fun {a c} hac => gr_adj.mpr ⟨(mk_mem_es G).mpr hac, (C.adj_sub hac).ne⟩⟩
  exact hreach.map g

omit [Fintype V] in
theorem walk_lift {S : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ E G S) :
    ∀ {u v : V}, (gr F).Walk u v → u ∈ S → ∃ p : G.Walk u v, p.toSubgraph ≤ mkSub G S F := by
  intro u v q
  induction q with
  | nil =>
    intro hu
    exact ⟨SimpleGraph.Walk.nil, (SimpleGraph.singletonSubgraph_le_iff _ _).mpr hu⟩
  | cons hadj q ih =>
    intro hu
    have h1 := (gr_adj.mp hadj).1
    have hE := (mk_mem_E G).mp (hF h1)
    obtain ⟨p, hp⟩ := ih hE.2.1
    refine ⟨SimpleGraph.Walk.cons hE.2.2 p, ?_⟩
    rw [SimpleGraph.Walk.toSubgraph]
    exact sup_le (SimpleGraph.subgraphOfAdj_le_of_adj (mkSub G S F) ⟨h1, hE.1, hE.2.1, hE.2.2⟩) hp

omit [Fintype V] in
theorem mkSub_connected {S : Finset V} {F : Finset (Sym2 V)} (hS : S.Nonempty) (hF : F ⊆ E G S)
    (hc : Conn S F) : (mkSub G S F).Connected := by
  rw [SimpleGraph.Subgraph.connected_iff_forall_exists_walk_subgraph]
  refine ⟨hS, ?_⟩
  intro u v hu hv
  obtain ⟨q⟩ := hc u hu v hv
  exact walk_lift G hF q hu

theorem vs_mkSub (S : Finset V) (F : Finset (Sym2 V)) : vs G (mkSub G S F) = S := by
  ext v
  rw [mem_vs]
  exact Finset.mem_coe

theorem es_mkSub {S : Finset V} {F : Finset (Sym2 V)} (hF : F ⊆ E G S) :
    es G (mkSub G S F) = F := by
  ext e
  induction e using Sym2.ind with
  | _ a c =>
    rw [mk_mem_es]
    constructor
    · exact fun h => h.1
    · intro h
      have hE := (mk_mem_E G).mp (hF h)
      exact ⟨h, hE.1, hE.2.1, hE.2.2⟩

theorem mkSub_vs_es (C : G.Subgraph) : mkSub G (vs G C) (es G C) = C := by
  apply SimpleGraph.Subgraph.ext
  · ext v
    exact mem_vs G
  · funext a c
    apply propext
    constructor
    · exact fun h => (mk_mem_es G).mp h.1
    · intro h
      exact ⟨(mk_mem_es G).mpr h, (mem_vs G).mpr (C.edge_vert h),
        (mem_vs G).mpr (C.edge_vert h.symm), C.adj_sub h⟩

theorem ncard_verts (C : G.Subgraph) : C.verts.ncard = (vs G C).card := by
  have h : C.verts = ((vs G C : Finset V) : Set V) := by
    ext v
    exact (mem_vs G).symm
  rw [h, Set.ncard_coe_finset]

theorem ncard_edges (C : G.Subgraph) : C.edgeSet.ncard = (es G C).card := by
  have h : C.edgeSet = ((es G C : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    simp [es]
  rw [h, Set.ncard_coe_finset]

theorem cover_iff (C : G.Subgraph) :
    (∀ ⦃u v : V⦄, G.Adj u v → u ∈ C.verts ∨ v ∈ C.verts) ↔ E G (Finset.univ \ vs G C) = ∅ := by
  constructor
  · intro h
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    induction e using Sym2.ind with
    | _ a c =>
      rw [mk_mem_E, Finset.mem_sdiff, Finset.mem_sdiff, mem_vs, mem_vs] at he
      rcases h he.2.2 with h' | h'
      · exact he.1.2 h'
      · exact he.2.1.2 h'
  · intro h u v huv
    by_contra hn
    rw [not_or] at hn
    have : s(u, v) ∈ E G (Finset.univ \ vs G C) := by
      rw [mk_mem_E, Finset.mem_sdiff, Finset.mem_sdiff, mem_vs, mem_vs]
      exact ⟨⟨Finset.mem_univ _, hn.1⟩, ⟨Finset.mem_univ _, hn.2⟩, huv⟩
    rw [h] at this
    exact absurd this (Finset.notMem_empty _)

theorem sum_cores (k : ℕ) (hk : 1 ≤ k) :
    ∑ᶠ C : {C : G.Subgraph // OMA.S_mo_143710.IsCore G C},
      (C.1.verts.ncard : ℤ) ^ k * (-1) ^ C.1.edgeSet.ncard
    = ∑ I : Finset V, if E G I = ∅ then
        ((Finset.univ \ I).card : ℤ) ^ k * b G (Finset.univ \ I) else 0 := by
  rw [finsum_eq_sum_of_fintype]
  rw [← Finset.sum_subtype (Finset.univ.filter (OMA.S_mo_143710.IsCore G)) (by simp)
    (fun C : G.Subgraph => (C.verts.ncard : ℤ) ^ k * (-1) ^ C.edgeSet.ncard)]
  rw [← Finset.sum_fiberwise _ (fun C : G.Subgraph => Finset.univ \ vs G C)]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hvs : ∀ C : G.Subgraph, Finset.univ \ vs G C = I → vs G C = Finset.univ \ I := by
    intro C h
    rw [← h, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
  by_cases hI : (Finset.univ \ I).Nonempty ∧ E G I = ∅
  · rw [if_pos hI.2, b, Finset.mul_sum]
    refine Finset.sum_nbij' (es G) (mkSub G (Finset.univ \ I)) ?_ ?_ ?_ ?_ ?_
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      have hv := hvs C hC.2
      rw [Finset.mem_filter, Finset.mem_powerset, ← hv]
      exact ⟨es_sub G C, conn_of_connected G hC.1.1⟩
    · intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hback : Finset.univ \ vs G (mkSub G (Finset.univ \ I) F) = I := by
        rw [vs_mkSub, Finset.sdiff_sdiff_eq_self (Finset.subset_univ _)]
      refine ⟨⟨mkSub_connected G hI.1 hF.1 hF.2, (cover_iff G _).mpr ?_⟩, hback⟩
      rw [hback]
      exact hI.2
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rw [← hvs C hC.2]
      exact mkSub_vs_es G C
    · intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      exact es_mkSub G hF.1
    · intro C hC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      rw [ncard_verts, ncard_edges, hvs C hC.2]
  · rw [Finset.sum_eq_zero]
    · split_ifs with hE
      · have hemp : Finset.univ \ I = ∅ := by
          by_contra hne
          exact hI ⟨Finset.nonempty_iff_ne_empty.mpr hne, hE⟩
        rw [hemp, Finset.card_empty]
        simp [show k ≠ 0 by omega]
      · rfl
    · intro C hC
      exfalso
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hC
      have hv := hvs C hC.2
      apply hI
      constructor
      · rw [← hv]
        obtain ⟨v, hv'⟩ := hC.1.1.nonempty
        exact ⟨v, (mem_vs G).mpr hv'⟩
      · rw [← hC.2]
        exact (cover_iff G C).mp hC.1.2

theorem pow_card_eq (S : Finset V) (k : ℕ) :
    ((S.card : ℤ)) ^ k = ∑ φ : Fin k → V, if (∀ i, φ i ∈ S) then (1 : ℤ) else 0 := by
  rw [Finset.sum_boole]
  have h : (Finset.univ.filter (fun φ : Fin k → V => ∀ i, φ i ∈ S))
      = Fintype.piFinset (fun _ => S) := by
    ext φ
    simp [Fintype.mem_piFinset]
  rw [h, Fintype.card_piFinset_const]
  push_cast
  rfl

theorem elser (hG : G.Connected) (k : ℕ) (hk : 1 ≤ k) : 0 ≤ OMA.S_mo_143710.f G k := by
  rw [OMA.S_mo_143710.f, sum_cores G k hk]
  have hrew : (-1 : ℤ) ^ (Fintype.card V + 1) * ∑ I : Finset V,
        (if E G I = ∅ then ((Finset.univ \ I).card : ℤ) ^ k * b G (Finset.univ \ I) else 0)
      = ∑ φ : Fin k → V, ∑ I : Finset V, (if E G I = ∅ ∧ ∀ i, φ i ∉ I then
          (-1 : ℤ) ^ (Fintype.card V + 1) * b G (Finset.univ \ I) else 0) := by
    rw [Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hE : E G I = ∅
    · rw [if_pos hE, pow_card_eq (Finset.univ \ I) k, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun φ _ => ?_
      by_cases hφ : ∀ i, φ i ∉ I
      · rw [if_pos (show ∀ i, φ i ∈ Finset.univ \ I from
            fun i => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hφ i⟩),
          if_pos (show E G I = ∅ ∧ ∀ i, φ i ∉ I from ⟨hE, hφ⟩)]
        ring
      · rw [if_neg (show ¬ ∀ i, φ i ∈ Finset.univ \ I from
            fun h => hφ (fun i => (Finset.mem_sdiff.mp (h i)).2)),
          if_neg (show ¬ (E G I = ∅ ∧ ∀ i, φ i ∉ I) from fun h => hφ h.2)]
        ring
    · rw [if_neg hE, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro φ _
      rw [if_neg (fun h => hE h.1)]
  rw [hrew]
  apply Finset.sum_nonneg
  intro φ _
  have hM : ∑ I : Finset V, (if E G I = ∅ ∧ ∀ i, φ i ∉ I then
        (-1 : ℤ) ^ (Fintype.card V + 1) * b G (Finset.univ \ I) else 0)
      = M G (φ ⟨0, hk⟩) Finset.univ (Finset.univ.image φ) := by
    rw [M, ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ \ insert (φ ⟨0, hk⟩) (Finset.univ.image φ)).powerset)]
    · refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.mem_powerset] at hI
      have hφ : ∀ i, φ i ∉ I := fun i hi => (Finset.mem_sdiff.mp (hI hi)).2
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem φ (Finset.mem_univ i)))
      by_cases hE : E G I = ∅
      · rw [if_pos ⟨hE, hφ⟩, if_pos hE, term_eq G (Finset.subset_univ I), Finset.card_univ]
      · rw [if_neg (fun h => hE h.1), if_neg hE]
    · intro I _ hI
      rw [Finset.mem_powerset] at hI
      apply if_neg
      rintro ⟨_, hφ⟩
      apply hI
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_image]
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro (rfl | ⟨i, _, rfl⟩)
      · exact hφ _ hy
      · exact hφ i hy
  rw [hM]
  refine M_nonneg G (φ ⟨0, hk⟩) _ Finset.univ (Finset.univ.image φ) rfl (Finset.mem_univ _) ?_
  intro x _ hxr
  right
  obtain ⟨p⟩ := hG.preconnected x (φ ⟨0, hk⟩)
  cases p with
  | nil => exact absurd rfl hxr
  | cons hadj _ => exact ⟨_, Finset.mem_univ _, hadj⟩

end Elser143710

theorem OMA.solution : type_of% @OMA.S_mo_143710.main := by
  intro V _ G hG k hk
  exact Elser143710.elser G hG k hk
