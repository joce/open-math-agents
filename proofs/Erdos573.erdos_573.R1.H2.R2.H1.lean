import OMAReductions.R_Erdos573_erdos_573_R1_H2_R2
import Mathlib

/-! The radius-two edge count in a triangle- and quadrilateral-free graph. -/

open SimpleGraph Finset

namespace GirthFiveTwoRoot

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def secondNeighbors (v : V) : Finset V :=
  (G.neighborFinset v).biUnion fun a => (G.neighborFinset a).erase v

def ballTwo (v : V) : Finset V :=
  insert v (G.neighborFinset v ∪ secondNeighbors G v)

def extraIntersection (u v : V) : Finset V :=
  (ballTwo G u ∩ ballTwo G v) \ (G.neighborFinset u ∪ G.neighborFinset v)

theorem mem_secondNeighbors {v w : V} :
    w ∈ secondNeighbors G v ↔ w ≠ v ∧ ∃ a, G.Adj v a ∧ G.Adj a w := by
  simp only [secondNeighbors, mem_biUnion, mem_neighborFinset, mem_erase]
  aesop

theorem mem_ballTwo {v w : V} :
    w ∈ ballTwo G v ↔ w = v ∨ G.Adj v w ∨ w ∈ secondNeighbors G v := by
  simp [ballTwo]

variable
  (h₃ : ∀ u a w, G.Adj u a → G.Adj a w → ¬ G.Adj u w)
  (h₄ : ∀ u w a b, u ≠ w → G.Adj u a → G.Adj a w → G.Adj u b → G.Adj b w → a = b)

include h₃ h₄ in
theorem card_ballTwo (v : V) :
    (ballTwo G v).card = 1 + ∑ a ∈ G.neighborFinset v, G.degree a := by
  have hv : v ∉ G.neighborFinset v ∪ secondNeighbors G v := by
    rw [mem_union, mem_neighborFinset, mem_secondNeighbors]
    simp
  have hd : Disjoint (G.neighborFinset v) (secondNeighbors G v) := by
    apply Finset.disjoint_left.mpr
    intro w hw h2
    obtain ⟨_, a, hva, haw⟩ := (mem_secondNeighbors G).mp h2
    exact h₃ v a w hva haw ((G.mem_neighborFinset _ _).mp hw)
  have hp : (↑(G.neighborFinset v) : Set V).PairwiseDisjoint fun a => (G.neighborFinset a).erase v := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro w hw₁ hw₂
    have hA := mem_erase.mp hw₁
    have hB := mem_erase.mp hw₂
    exact hab (h₄ v w a b hA.1.symm ((G.mem_neighborFinset _ _).mp ha)
      ((G.mem_neighborFinset _ _).mp hA.2) ((G.mem_neighborFinset _ _).mp hb) ((G.mem_neighborFinset _ _).mp hB.2))
  have hsum : (∑ a ∈ G.neighborFinset v, ((G.neighborFinset a).erase v).card) +
      (G.neighborFinset v).card = ∑ a ∈ G.neighborFinset v, G.degree a := by
    calc
      _ = ∑ a ∈ G.neighborFinset v, (((G.neighborFinset a).erase v).card + 1) := by
        rw [sum_add_distrib]
        simp
      _ = _ := by
        apply sum_congr rfl
        intro a ha
        have hav : v ∈ G.neighborFinset a := (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm
        rw [card_erase_add_one hav, card_neighborFinset_eq_degree]
  rw [ballTwo, card_insert_of_notMem hv, card_union_of_disjoint hd, secondNeighbors, card_biUnion hp]
  omega

theorem neighborFinset_subset_ballTwo_of_adj {u v : V} (huv : G.Adj u v) :
    G.neighborFinset u ⊆ ballTwo G v := by
  intro w hw
  rw [mem_ballTwo]
  by_cases he : w = v
  · exact Or.inl he
  · exact Or.inr (Or.inr ((mem_secondNeighbors G).mpr
      ⟨he, u, huv.symm, (G.mem_neighborFinset _ _).mp hw⟩))

include h₃ in
theorem intersection_ballTwo_card {u v : V} (huv : G.Adj u v) :
    (ballTwo G u ∩ ballTwo G v).card = G.degree u + G.degree v + (extraIntersection G u v).card := by
  have hp : G.neighborFinset u ∪ G.neighborFinset v ⊆ ballTwo G u ∩ ballTwo G v := by
    intro w hw
    rw [mem_inter]
    rcases mem_union.mp hw with hu | hv
    · exact ⟨(mem_ballTwo G).mpr (Or.inr (Or.inl ((G.mem_neighborFinset _ _).mp hu))),
        neighborFinset_subset_ballTwo_of_adj G huv hu⟩
    · exact ⟨neighborFinset_subset_ballTwo_of_adj G huv.symm hv,
        (mem_ballTwo G).mpr (Or.inr (Or.inl ((G.mem_neighborFinset _ _).mp hv)))⟩
  have hd : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.mpr
    intro w hu hv
    exact h₃ u v w huv ((G.mem_neighborFinset _ _).mp hv) ((G.mem_neighborFinset _ _).mp hu)
  have hc := card_sdiff_add_card_eq_card hp
  rw [card_union_of_disjoint hd, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hc
  unfold extraIntersection
  omega

include h₃ h₄ in
theorem twoRoot_bound {u v : V} (huv : G.Adj u v) :
    2 + (∑ a ∈ G.neighborFinset u, G.degree a) + (∑ a ∈ G.neighborFinset v, G.degree a) ≤
      Fintype.card V + G.degree u + G.degree v + (extraIntersection G u v).card := by
  have hu := card_ballTwo G h₃ h₄ u
  have hv := card_ballTwo G h₃ h₄ v
  have hi := intersection_ballTwo_card G h₃ huv
  have hc := card_union_add_card_inter (ballTwo G u) (ballTwo G v)
  have hb := card_le_univ (ballTwo G u ∪ ballTwo G v)
  omega

theorem mem_extraIntersection {u v w : V} (huv : G.Adj u v) :
    w ∈ extraIntersection G u v ↔
      ¬ G.Adj u w ∧ ¬ G.Adj v w ∧ w ≠ u ∧ w ≠ v ∧
      (∃ a, G.Adj u a ∧ G.Adj a w) ∧ (∃ b, G.Adj v b ∧ G.Adj b w) := by
  simp only [extraIntersection, mem_sdiff, mem_inter, mem_union, mem_neighborFinset,
    mem_ballTwo, mem_secondNeighbors]
  constructor
  · intro ⟨⟨hu, hv⟩, hno⟩
    have hNu := fun hu' => hno (Or.inl hu')
    have hNv := fun hv' => hno (Or.inr hv')
    have hwu : w ≠ u := by
      intro he
      subst w
      exact hNv huv.symm
    have hwv : w ≠ v := by
      intro he
      subst w
      exact hNu huv
    exact ⟨hNu, hNv, hwu, hwv,
      ((hu.resolve_left hwu).resolve_left hNu).2, ((hv.resolve_left hwv).resolve_left hNv).2⟩
  · rintro ⟨hNu, hNv, hwu, hwv, ha, hb⟩
    exact ⟨⟨Or.inr (Or.inr ⟨hwu, ha⟩), Or.inr (Or.inr ⟨hwv, hb⟩)⟩,
      fun h => h.elim hNu hNv⟩


end GirthFiveTwoRoot
open Finset

namespace GirthFiveTwoRoot

theorem third_moment_of_reciprocal_bound {ι : Type*} (S : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ S, 0 < r i) {n : ℝ} (_hn : 0 ≤ n) (hsum : ∑ i ∈ S, (r i)⁻¹ ≤ n) :
    (S.card : ℝ)^3 ≤ n^2 * (∑ i ∈ S, r i ^ 2) := by
  let M := (S.card : ℝ)
  let X := ∑ i ∈ S, r i
  let Y := ∑ i ∈ S, r i ^ 2
  have hx : 0 ≤ X := sum_nonneg fun i hi => (hr i hi).le
  have h0 := sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun _ => (1 : ℝ)) (f := r) (g := fun i => (r i)⁻¹)
    (fun i hi => (hr i hi).le) (fun i hi => inv_nonneg.mpr (hr i hi).le)
    (fun i hi => by simp [(hr i hi).ne'])
  have hCS₁ : M^2 ≤ X*n := by
    have h := mul_le_mul_of_nonneg_left hsum hx
    exact (by simpa [M,X] using h0 : M^2 ≤ X*(∑ i ∈ S, (r i)⁻¹)).trans h
  have hCS₂ : X^2 ≤ M*Y := by
    simpa [M,X,Y] using sum_sq_le_sum_mul_sum_of_sq_le_mul S
      (r := r) (f := fun _ => (1 : ℝ)) (g := fun i => r i ^ 2)
      (fun _ _ => zero_le_one) (fun i _ => sq_nonneg (r i)) (fun i _ => by simp)
  have hM : 0 ≤ M := by positivity
  have hpow := pow_le_pow_left₀ (sq_nonneg M) hCS₁ 2
  have hbig : M^3*M ≤ (n^2*Y)*M := calc
    _ = (M^2)^2 := by ring
    _ ≤ (X*n)^2 := hpow
    _ = X^2*n^2 := by ring
    _ ≤ (M*Y)*n^2 := mul_le_mul_of_nonneg_right hCS₂ (sq_nonneg n)
    _ = _ := by ring
  by_cases hm : M = 0
  · rw [show (S.card : ℝ) = M from rfl, hm, zero_pow (by decide : 3 ≠ 0)]
    exact mul_nonneg (sq_nonneg n) (sum_nonneg fun i _ => sq_nonneg (r i))
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne hM (Ne.symm hm))).mp hbig

theorem sqrt_product_inv_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.sqrt (a*b))⁻¹ ≤ (a⁻¹ + b⁻¹)/2 := by
  let r := Real.sqrt (a*b)
  change r⁻¹ ≤ (a⁻¹ + b⁻¹)/2
  have hr : 0 < r := Real.sqrt_pos.2 (mul_pos ha hb)
  have hrs : r^2 = a*b := Real.sq_sqrt (by positivity)
  have hab : 2*r ≤ a+b := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith [sq_nonneg (a-b)]
  apply (mul_le_mul_iff_left₀ (show 0 < 2*a*b by positivity)).mp
  have h1 : r⁻¹ * (2*a*b) = 2*r := by
    rw [mul_assoc, ← hrs, pow_two]
    field_simp
  have h2 : ((a⁻¹+b⁻¹)/2) * (2*a*b) = a+b := by (field_simp; ring)
  simpa only [h1,h2] using hab

theorem degree_product_moment {ι : Type*} (S : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ S, 0 < a i) (hb : ∀ i ∈ S, 0 < b i) {n : ℝ} (hn : 0 ≤ n)
    (hs : ∑ i ∈ S, ((a i)⁻¹ + (b i)⁻¹)/2 ≤ n) :
    (S.card : ℝ)^3 ≤ n^2 * (∑ i ∈ S, a i * b i) := by
  let r i := Real.sqrt (a i*b i)
  have hr i hi : 0 < r i := Real.sqrt_pos.mpr (mul_pos (ha i hi) (hb i hi))
  have hinv : (∑ i ∈ S, (r i)⁻¹) ≤ n :=
    (sum_le_sum fun i hi => sqrt_product_inv_le (ha i hi) (hb i hi)).trans hs
  have hsq : ∑ i ∈ S, r i ^ 2 = ∑ i ∈ S, a i*b i := by
    exact sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (ha i hi).le (hb i hi).le)
  simpa only [hsq] using third_moment_of_reciprocal_bound S r hr hn hinv

theorem cycles_from_supercritical_density {t m c ε : ℝ} (ht : 0 < t) (hε : 0 < ε)
    (hsize : 2 ≤ ε*t) (hcrit : (1+ε)*t^3 ≤ m)
    (hMoore : 2*m^3/t^4 ≤ 2*t^2*m + 4*t^4 + 5*c) :
    (2/5)*ε*t^5 ≤ c := by
  have hm : t^3 ≤ m := by nlinarith [mul_nonneg hε.le (show 0 ≤ t^3 by positivity)]
  have hm0 : 0 ≤ m := (by positivity : 0 ≤ t^3).trans hm
  have hsq : (1+2*ε)*t^6 ≤ m^2 := calc
    _ ≤ ((1+ε)*t^3)^2 := by
      have h := mul_nonneg (sq_nonneg ε) (show 0 ≤ t^6 by positivity)
      nlinarith
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hcrit 2
  have hprod : 2*t^2*m + 4*ε*t^2*m ≤ 2*m^3/t^4 := by
    apply (le_div_iff₀ (show 0 < t^4 by positivity)).mpr
    calc
      _ = ((1+2*ε)*t^6)*(2*m) := by ring
      _ ≤ m^2*(2*m) := mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = _ := by ring
  have hl : 4*ε*t^5 ≤ 4*ε*t^2*m := by
    calc
      _ = (4*ε*t^2)*t^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  have he : 4*t^4 ≤ 2*ε*t^5 := by
    calc
      _ = 2*(2*t^4) := by ring
      _ ≤ (ε*t)*(2*t^4) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = _ := by ring
  have hc : 2*ε*t^5 ≤ 5*c := by linarith
  linarith

end GirthFiveTwoRoot
open SimpleGraph Finset

namespace GirthFiveTwoRoot

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def adjPairs : Finset (V × V) := univ.filter fun z => G.Adj z.1 z.2

omit [DecidableEq V] in
theorem sum_adjPairs {R : Type*} [AddCommMonoid R] (f : V → V → R) :
    ∑ z ∈ adjPairs G, f z.1 z.2 = ∑ u, ∑ v ∈ G.neighborFinset u, f u v := by
  rw [adjPairs, sum_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro u hu
  rw [← sum_filter]
  congr 1
  ext v
  simp

omit [DecidableEq V] in
theorem sum_adjPairs_swap {R : Type*} [AddCommMonoid R] (f : V → V → R) :
    ∑ z ∈ adjPairs G, f z.1 z.2 = ∑ z ∈ adjPairs G, f z.2 z.1 := by
  apply sum_equiv (Equiv.prodComm V V)
  · intro z
    simp [adjPairs, G.adj_comm]
  · intro z _
    rfl

theorem sum_adjPairs_left (f : V → ℝ) :
    ∑ z ∈ adjPairs G, f z.1 = ∑ u, (G.degree u : ℝ) * f u := by
  rw [sum_adjPairs G (fun u _ => f u)]
  simp [card_neighborFinset_eq_degree, nsmul_eq_mul]

variable
  (h₃ : ∀ u a w, G.Adj u a → G.Adj a w → ¬ G.Adj u w)
  (h₄ : ∀ u w a b, u ≠ w → G.Adj u a → G.Adj a w → G.Adj u b → G.Adj b w → a = b)

set_option maxHeartbeats 3000000 in
include h₃ h₄ in
theorem global_twoRoot_bound :
    (∑ z ∈ adjPairs G, (G.degree z.1 : ℝ) * (G.degree z.2 : ℝ)) ≤
      (Fintype.card V : ℝ) * G.edgeFinset.card + (Fintype.card V : ℝ)^2 +
        (∑ z ∈ adjPairs G, ((extraIntersection G z.1 z.2).card : ℝ))/2 := by
  let d := fun v => (G.degree v : ℝ)
  let A := fun v => ∑ a ∈ G.neighborFinset v, d a
  let n : ℝ := Fintype.card V
  let m : ℝ := G.edgeFinset.card
  let X := ∑ z ∈ adjPairs G, d z.1*d z.2
  let Y := ∑ v, d v * d v
  let Z := ∑ z ∈ adjPairs G, ((extraIntersection G z.1 z.2).card : ℝ)
  have hcard : ((adjPairs G).card : ℝ) = 2*m := by
    dsimp only [m]
    have hNat : (adjPairs G).card = 2*G.edgeFinset.card := by
      simpa [adjPairs] using (G.two_mul_card_edgeFinset).symm
    exact_mod_cast hNat
  have hX : (∑ z ∈ adjPairs G, A z.1) = X := by
    rw [sum_adjPairs_left]
    unfold X A
    rw [sum_adjPairs G (fun u v => d u*d v)]
    simp only [mul_sum, d]
  have hX' : (∑ z ∈ adjPairs G, A z.2) = X := by
    rw [← sum_adjPairs_swap G (fun u _ => A u), hX]
  have hY : (∑ z ∈ adjPairs G, d z.1) = Y := sum_adjPairs_left G d
  have hY' : (∑ z ∈ adjPairs G, d z.2) = Y := by
    rw [← sum_adjPairs_swap G (fun u _ => d u), hY]
  have hYn : Y ≤ n^2 := by
    rw [← hY', sum_adjPairs G (fun _ v => d v)]
    have hn (v : V) : A v ≤ n := by
      have hball := card_ballTwo G h₃ h₄ v
      have hle := card_le_univ (ballTwo G v)
      have hk : (∑ a ∈ G.neighborFinset v, G.degree a) ≤ Fintype.card V := by omega
      dsimp only [A,n,d]
      exact_mod_cast hk
    calc
      _ ≤ ∑ _v : V, n := sum_le_sum fun v _ => hn v
      _ = n^2 := by simp [n, nsmul_eq_mul, pow_two]
  have hlocal (z : V × V) (hz : z ∈ adjPairs G) :
      2 + A z.1 + A z.2 ≤ n + d z.1 + d z.2 + ((extraIntersection G z.1 z.2).card : ℝ) := by
    have h := twoRoot_bound G h₃ h₄ (mem_filter.mp hz).2
    dsimp only [A,n,d]
    exact_mod_cast h
  have htotal := sum_le_sum (f := fun z : V × V => 2 + A z.1 + A z.2) hlocal
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, hcard, hX, hX', hY, hY'] at htotal
  have hm : 0 ≤ m := by positivity
  change X ≤ n*m + n^2 + Z/2
  change 2*m*2 + X + X ≤ 2*m*n + Y + Y + Z at htotal
  linarith only [htotal, hYn, hm]

theorem adjPairs_degree_product_lower :
    ((2 : ℝ) * G.edgeFinset.card)^3 ≤
      (Fintype.card V : ℝ)^2 * ∑ z ∈ adjPairs G, (G.degree z.1 : ℝ) * (G.degree z.2 : ℝ) := by
  let d := fun v => (G.degree v : ℝ)
  have hpos₁ (z : V × V) (hz : z ∈ adjPairs G) : 0 < d z.1 := by
    have hv := (G.mem_neighborFinset z.1 z.2).mpr (mem_filter.mp hz).2
    have hp := Finset.card_pos.mpr ⟨z.2, hv⟩
    rw [card_neighborFinset_eq_degree] at hp
    change 0 < (G.degree z.1 : ℝ)
    exact_mod_cast hp
  have hpos₂ (z : V × V) (hz : z ∈ adjPairs G) : 0 < d z.2 := by
    apply hpos₁ (z.2,z.1)
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.symm⟩
  have hinv₁ : (∑ z ∈ adjPairs G, (d z.1)⁻¹) ≤ (Fintype.card V : ℝ) := by
    rw [sum_adjPairs_left G (fun v => (d v)⁻¹)]
    calc
      _ ≤ ∑ _v : V, (1 : ℝ) := sum_le_sum fun v _ => by
        change d v * (d v)⁻¹ ≤ 1
        by_cases h : d v = 0 <;> simp [h]
      _ = _ := by simp
  have hinv₂ : (∑ z ∈ adjPairs G, (d z.2)⁻¹) ≤ (Fintype.card V : ℝ) := by
    rw [← sum_adjPairs_swap G (fun u _ => (d u)⁻¹)]
    exact hinv₁
  have hr : (∑ z ∈ adjPairs G, ((d z.1)⁻¹+(d z.2)⁻¹)/2) ≤ (Fintype.card V : ℝ) := by
    rw [← sum_div, sum_add_distrib]
    linarith
  have h := degree_product_moment (adjPairs G) (d ∘ Prod.fst) (d ∘ Prod.snd)
    hpos₁ hpos₂ (by positivity : 0 ≤ (Fintype.card V : ℝ)) hr
  have he : ((adjPairs G).card : ℝ) = 2 * G.edgeFinset.card := by
    have hNat : (adjPairs G).card = 2*G.edgeFinset.card := by
      simpa [adjPairs] using (G.two_mul_card_edgeFinset).symm
    exact_mod_cast hNat
  simpa only [he, Function.comp_apply] using h

end GirthFiveTwoRoot
open SimpleGraph Finset
open scoped SimpleGraph

namespace GirthFiveTwoRoot

variable {V : Type*} (G : SimpleGraph V)

theorem no_triangle_of_free (hf : (cycleGraph 3).Free G) :
    ∀ u a w, G.Adj u a → G.Adj a w → ¬ G.Adj u w := by
  intro u a w hua haw huw
  let f : Fin 3 → V := ![u,a,w]
  have h01 := hua.ne
  have h02 := huw.ne
  have h12 := haw.ne
  have hi : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp [f, h01, h02, h12, h01.symm, h02.symm, h12.symm] at he ⊢
  apply hf
  refine ⟨⟨{ toFun := f, map_rel' := ?_ }, hi⟩⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;>
    first
      | exact hua
      | exact hua.symm
      | exact haw
      | exact haw.symm
      | exact huw
      | exact huw.symm
      | exact False.elim ((by decide : ¬ (cycleGraph 3).Adj _ _) hadj)

theorem common_neighbor_unique_of_free (hf : (cycleGraph 4).Free G) :
    ∀ u w a b, u ≠ w → G.Adj u a → G.Adj a w → G.Adj u b → G.Adj b w → a = b := by
  intro u w a b huw hua haw hub hbw
  by_contra hab
  let f : Fin 4 → V := ![u,a,w,b]
  have h01 := hua.ne
  have h02 := huw
  have h03 := hub.ne
  have h12 := haw.ne
  have h13 := hab
  have h23 := hbw.symm.ne
  have hi : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp [f, h01, h02, h03, h12, h13, h23,
        h01.symm, h02.symm, h03.symm, h12.symm, Ne.symm h13, h23.symm] at he ⊢
  apply hf
  refine ⟨⟨{ toFun := f, map_rel' := ?_ }, hi⟩⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;>
    first
      | exact hua
      | exact hua.symm
      | exact haw
      | exact haw.symm
      | exact hub
      | exact hub.symm
      | exact hbw
      | exact hbw.symm
      | exact False.elim ((by decide : ¬ (cycleGraph 4).Adj _ _) hadj)

end GirthFiveTwoRoot
open scoped SimpleGraph

namespace GirthFiveTwoRoot

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (h₃ : ∀ u a w, G.Adj u a → G.Adj a w → ¬ G.Adj u w)

include h₃ in
theorem anchored_copy_of_extra {u v w : V} (huv : G.Adj u v)
    (hw : w ∈ extraIntersection G u v) :
    ∃ C : (cycleGraph 5).Copy G, C 0 = u ∧ C 2 = w ∧ C 4 = v := by
  obtain ⟨hNu, hNv, hwu, hwv, ⟨a, hua, haw⟩, ⟨b,hvb,hbw⟩⟩ :=
    (mem_extraIntersection G huv).mp hw
  let f : Fin 5 → V := ![u,a,w,b,v]
  have h01 := hua.ne
  have h02 := hwu.symm
  have h03 : u ≠ b := by intro h; subst b; exact hNu hbw
  have h04 := huv.ne
  have h12 := haw.ne
  have h13 : a ≠ b := by intro h; subst b; exact h₃ u v a huv hvb hua
  have h14 : a ≠ v := by intro h; subst a; exact hNv haw
  have h23 := hbw.symm.ne
  have h24 := hwv
  have h34 := hvb.symm.ne
  have hf : Function.Injective f := by
    intro i j he
    fin_cases i <;> fin_cases j <;>
      simp [f,h01,h02,h03,h04,h12,h13,h14,h23,h24,h34,
        h01.symm,h02.symm,h03.symm,h04.symm,h12.symm,h13.symm,h14.symm,h23.symm,h24.symm,h34.symm] at he ⊢
  have hC : ∀ {i j}, (cycleGraph 5).Adj i j → G.Adj (f i) (f j) := by
    intro i j hadj
    fin_cases i <;> fin_cases j <;>
      first
        | exact hua
        | exact hua.symm
        | exact haw
        | exact haw.symm
        | exact huv
        | exact huv.symm
        | exact hbw
        | exact hbw.symm
        | exact hvb
        | exact hvb.symm
        | exact False.elim ((by decide : ¬ (cycleGraph 5).Adj _ _) hadj)
  let C : (cycleGraph 5).Copy G := ⟨{toFun := f, map_rel' := hC}, hf⟩
  exact ⟨C, rfl, rfl, rfl⟩

set_option maxHeartbeats 1000000 in
include h₃ in
theorem sum_extra_le_labelledCount :
    (∑ p ∈ adjPairs G, (extraIntersection G p.1 p.2).card) ≤
      G.labelledCopyCount (cycleGraph 5) := by
  classical
  let S := (adjPairs G).sigma fun p => extraIntersection G p.1 p.2
  let anchors (C : (cycleGraph 5).Copy G) : Σ (_ : V × V), V := ⟨(C 0,C 4),C 2⟩
  have hsub : S ⊆ (univ : Finset ((cycleGraph 5).Copy G)).image anchors := by
    intro z hz
    obtain ⟨hp, hw⟩ := mem_sigma.mp hz
    have hav : G.Adj z.1.1 z.1.2 := (mem_filter.mp hp).2
    obtain ⟨C, h0,h2,h4⟩ := anchored_copy_of_extra G h₃ hav hw
    refine mem_image.mpr ⟨C, mem_univ _, ?_⟩
    cases z
    dsimp [anchors] at *
    rw [h0,h4,h2]
  have hc : S.card ≤ Fintype.card ((cycleGraph 5).Copy G) :=
    (card_le_card hsub).trans (card_image_le.trans_eq (card_univ))
  have hL : G.labelledCopyCount (cycleGraph 5) = Nat.card ((cycleGraph 5).Copy G) := by
    unfold SimpleGraph.labelledCopyCount
    exact Fintype.card_eq_nat_card
  calc
    (∑ p ∈ adjPairs G, (extraIntersection G p.1 p.2).card) = S.card := (card_sigma _ _).symm
    _ ≤ Nat.card ((cycleGraph 5).Copy G) := hc.trans_eq Fintype.card_eq_nat_card
    _ = G.labelledCopyCount (cycleGraph 5) := hL.symm

end GirthFiveTwoRoot
open SimpleGraph Finset

namespace GirthFiveTwoRoot

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem many_labelled_five_cycles (h3 : (cycleGraph 3).Free G) (h4 : (cycleGraph 4).Free G)
    {t ε : ℝ} (ht : 0 < t) (hε : 0 < ε) (hsize : 2 ≤ ε*t)
    (hn : (Fintype.card V : ℝ) = 2*t^2) (hm : (1+ε)*t^3 ≤ (G.edgeFinset.card : ℝ)) :
    4*ε*t^5 ≤ (G.labelledCopyCount (cycleGraph 5) : ℝ) := by
  let n : ℝ := Fintype.card V
  let m : ℝ := G.edgeFinset.card
  let L : ℝ := G.labelledCopyCount (cycleGraph 5)
  let X := ∑ z ∈ adjPairs G, (G.degree z.1 : ℝ) * (G.degree z.2 : ℝ)
  let Z := ∑ z ∈ adjPairs G, ((extraIntersection G z.1 z.2).card : ℝ)
  have h₃ := no_triangle_of_free G h3
  have h₄ := common_neighbor_unique_of_free G h4
  have h1 : X ≤ n*m+n^2+Z/2 := global_twoRoot_bound G h₃ h₄
  have h2 : Z ≤ L := by
    dsimp only [Z,L]
    exact_mod_cast sum_extra_le_labelledCount G h₃
  have h3' : (2*m)^3 ≤ n^2*X := adjPairs_degree_product_lower G
  have h4' : (2*m)^3 ≤ n^2*(n*m+n^2+L/2) :=
    h3'.trans (mul_le_mul_of_nonneg_left (h1.trans (by linarith only [h2])) (sq_nonneg n))
  have hn' : n = 2*t^2 := hn
  rw [hn'] at h4'
  have hmoore : 2*m^3/t^4 ≤ 2*t^2*m+4*t^4+5*(L/10) := by
    apply (div_le_iff₀ (show 0 < t^4 by positivity)).mpr
    nlinarith only [h4']
  have h5 := cycles_from_supercritical_density ht hε hsize hm hmoore
  change 4*ε*t^5 ≤ L
  linarith only [h5]

end GirthFiveTwoRoot
open Filter SimpleGraph
open scoped Topology

namespace GirthFiveTwoRoot

theorem sparse_five_cycle_upper :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (cycleGraph 3).Free G → (cycleGraph 4).Free G →
      (G.labelledCopyCount (cycleGraph 5) : ℝ) < 4*ε*(Real.sqrt ((n : ℝ)/2))^5 →
      (G.edgeFinset.card : ℝ) ≤ (1+ε)*((n : ℝ)/2)^(3/2 : ℝ) := by
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge (2*((2/ε)^2))
  filter_upwards [eventually_ge_atTop N] with n hn
  intro G _ hfree3 hfree4 hcycles
  let t := Real.sqrt ((n : ℝ)/2)
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : 2/ε ≤ t := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    linarith only [hN, hn']
  have ht : 0 < t := (by positivity : 0 < 2/ε).trans_le hroot
  have hsize : 2 ≤ ε*t := by
    simpa only [mul_comm t ε] using (div_le_iff₀ hε).mp hroot
  have hsq : (Fintype.card (Fin n) : ℝ) = 2*t^2 := by
    rw [Fintype.card_fin, show t^2 = (n:ℝ)/2 from Real.sq_sqrt (by positivity)]
    ring
  have hpow : t^3 = ((n : ℝ)/2)^(3/2 : ℝ) := by
    dsimp [t]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  by_contra! hm
  rw [← hpow] at hm
  exact (not_le_of_gt hcycles) (many_labelled_five_cycles G hfree3 hfree4 ht hε hsize hsq hm.le)

end GirthFiveTwoRoot

theorem OMA.solution : OMA.R_Erdos573_erdos_573_R1_H2_R2.H1 :=
  GirthFiveTwoRoot.sparse_five_cycle_upper
