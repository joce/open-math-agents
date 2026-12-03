import OMAReductions.R_oeis_a076043_R1
import Mathlib

/-! An elementary bound for square factors of even squares minus a squarefree integer. -/

namespace OMA.A076043Squarefree

open Finset

private def squareRoots (a p : ℕ) [NeZero (p^2)] : Finset (ZMod (p^2)) :=
  univ.filter fun r => ((2 : ZMod (p^2))*r)^2 = (a : ZMod (p^2))

private theorem squareRoots_card (a p : ℕ) (ha : Squarefree a) (hp : p.Prime)
    (hp3 : 3 ≤ p) [NeZero (p^2)] : (squareRoots a p).card ≤ 2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  let R := ZMod (p^2)
  let red : R →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide : (2:ℕ) ≠ 0)) (ZMod p)
  have redCast (r : R) : red r = (r.val : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val r]
    exact map_natCast red r.val
  have unit_of_red (r : R) (hr : red r ≠ 0) : IsUnit r := by
    rw [← ZMod.natCast_zmod_val r]
    apply (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).mpr
    intro hd
    exact hr ((redCast r).trans ((ZMod.natCast_eq_zero_iff _ _).mpr hd))
  have h4 : (4 : R) = (2 : R)^2 := by norm_num
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hu2 : IsUnit (2 : R) := unit_of_red 2 (by simpa only [map_ofNat] using htwo)
  have hu4 : IsUnit (4 : R) := h4.symm ▸ hu2.pow 2
  have haNZ : (a : R) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff a (p^2)).mp h
    exact (Nat.squarefree_iff_prime_squarefree.mp ha p hp) (by simpa [pow_two] using hd)
  by_cases hn : (squareRoots a p).Nonempty
  · obtain ⟨r,hr⟩ := hn
    have hrEq : ((2:R)*r)^2 = (a:R) := (Finset.mem_filter.mp hr).2
    have hr0 : red r ≠ 0 := by
      intro hz
      rw [redCast, ZMod.natCast_eq_zero_iff] at hz
      obtain ⟨k,hk⟩ := hz
      have hsq : r^2 = 0 := by
        rw [← ZMod.natCast_zmod_val r, ← Nat.cast_pow, hk, mul_pow,
          Nat.cast_mul, ZMod.natCast_self, zero_mul]
      exact haNZ (by rw [← hrEq,mul_pow,hsq,mul_zero])
    have hs : squareRoots a p ⊆ ({r,-r} : Finset R) := by
      intro s hs
      have hsEq : ((2:R)*s)^2 = (a:R) := (Finset.mem_filter.mp hs).2
      have hf : (s-r)*(s+r) = 0 := by
        apply hu4.isRegular.left
        change (4:R)*((s-r)*(s+r)) = (4:R)*0
        rw [mul_zero]
        linear_combination hsEq-hrEq
      by_cases hSub : red (s-r) = 0
      · have hAdd : red (s+r) ≠ 0 := by
          intro he
          rw [map_sub] at hSub
          rw [map_add,sub_eq_zero.mp hSub,← two_mul] at he
          exact (mul_ne_zero htwo hr0) he
        have hzero : s-r = 0 := (unit_of_red _ hAdd).isRegular.right
          (by simpa only [zero_mul] using hf)
        have he := sub_eq_zero.mp hzero
        simp [he]
      · have hzero : s+r = 0 := (unit_of_red _ hSub).isRegular.left
          (by simpa only [mul_zero] using hf)
        simp [eq_neg_of_add_eq_zero_left hzero]
    exact (card_le_card hs).trans (by simpa using card_insert_le r ({-r} : Finset R))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,card_empty]
    omega

private def hitSet (a X p : ℕ) : Finset ℕ :=
  (range X).filter fun t => ((2 : ZMod (p^2))*(t : ZMod (p^2)))^2 = (a : ZMod (p^2))

private theorem hitSet_card (a X p : ℕ) (ha : Squarefree a) (hp : p.Prime) (hp3 : 3 ≤ p) :
    (hitSet a X p).card ≤ 2*(X/(p^2)+1) := by
  let _ : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f : ℕ → ℕ × ZMod (p^2) := fun t => (t/(p^2),(t:ZMod (p^2)))
  have hi : (hitSet a X p).card ≤
      ((range (X/(p^2)+1)) ×ˢ squareRoots a p).card := by
    apply card_le_card_of_injOn f
    · intro t ht
      obtain ⟨htX, hroot⟩ := mem_filter.mp ht
      refine mem_product.mpr ⟨mem_range.mpr ?_, mem_filter.mpr ⟨mem_univ _,hroot⟩⟩
      have hdiv := Nat.div_le_div_right (Nat.le_of_lt (mem_range.mp htX)) (c:=p^2)
      exact Nat.lt_succ_of_le hdiv
    · intro t ht u hu he
      have hquot : t/(p^2) = u/(p^2) := congrArg Prod.fst he
      have hmod := (ZMod.natCast_eq_natCast_iff t u (p^2)).mp (congrArg Prod.snd he)
      have ht' := Nat.mod_add_div t (p^2)
      have hu' := Nat.mod_add_div u (p^2)
      rw [hquot, hmod] at ht'
      omega
  rw [card_product,card_range] at hi
  exact hi.trans (by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (squareRoots_card a p ha hp hp3))

private theorem square_floor_gap (X k : ℕ) (hk : 0 < k) :
    X / ((2*k+1)^2) ≤ X/(4*k) - X/(4*(k+1)) := by
  let u := X / ((2*k+1)^2)
  let v := X / (4*(k+1))
  have hU : (4*k*(k+1))*u ≤ X := by
    calc
      _ ≤ ((2*k+1)^2)*u := Nat.mul_le_mul_right _ (by nlinarith)
      _ ≤ X := Nat.mul_div_le _ _
  have hV : (4*(k+1))*v ≤ X := Nat.mul_div_le _ _
  have hw : (u+v)*(4*k)*(k+1) ≤ X*(k+1) := by
    calc
      _ = (4*k*(k+1))*u + k*((4*(k+1))*v) := by ring
      _ ≤ X+k*X := Nat.add_le_add hU (Nat.mul_le_mul_left _ hV)
      _ = _ := by ring
  have hUV : (u+v)*(4*k) ≤ X :=
    Nat.le_of_mul_le_mul_right hw (by omega)
  exact Nat.le_sub_of_add_le ((Nat.le_div_iff_mul_le (by omega)).mpr hUV)

private theorem floor_telescope (X k : ℕ) :
    (∑ i ∈ range k, (X/(4*(i+1)) - X/(4*(i+2)))) =
      X/4-X/(4*(k+1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    change X/4-X/(4*(k+1)) + (X/(4*(k+1))-X/(4*(k+2))) = X/4-X/(4*(k+2))
    have hm1 : X/(4*(k+2)) ≤ X/(4*(k+1)) := Nat.div_le_div_left (by omega) (by positivity)
    have hm2 : X/(4*(k+1)) ≤ X/4 := Nat.div_le_div_left (by omega) (by decide)
    omega

private def countedPrimes (X : ℕ) : Finset ℕ :=
  (Nat.primesLE (2*X)).filter fun p => 3 ≤ p

private theorem odd_prime_floor_sum (X : ℕ) :
    (∑ p ∈ countedPrimes X, X/(p^2)) ≤ X/4 := by
  let f : ℕ → ℕ := fun i => 2*(i+1)+1
  have hsub : countedPrimes X ⊆ (range X).image f := by
    intro p hp
    obtain ⟨hpm,hp3⟩ := mem_filter.mp hp
    obtain ⟨hpX,hpp⟩ := Nat.mem_primesLE.mp hpm
    obtain ⟨k,hk⟩ := hpp.odd_of_ne_two (by omega)
    exact mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by dsimp [f]; omega⟩
  calc
    _ ≤ ∑ p ∈ (range X).image f, X/(p^2) := sum_le_sum_of_subset hsub
    _ = ∑ i ∈ range X, X/((2*(i+1)+1)^2) := by
      rw [sum_image]
      intro i hi j hj h
      dsimp [f] at h
      omega
    _ ≤ ∑ i ∈ range X, (X/(4*(i+1))-X/(4*(i+2))) :=
      sum_le_sum fun i _ => square_floor_gap X (i+1) (by omega)
    _ ≤ _ := by rw [floor_telescope]; exact Nat.sub_le _ _



private def wheel : ℕ := 3217644767340672907899084554130
private def wheelTot : ℕ := 400440702414394285778534400000

private theorem wheelTot_eq : wheel.totient = wheelTot := by
  unfold wheel wheelTot
  rw [show 3217644767340672907899084554130 = 40729680599249024150621323470*79 by decide, Nat.totient_mul (by decide : Nat.Coprime 40729680599249024150621323470 79),
    Nat.totient_prime (by decide : Nat.Prime 79)]
  rw [show 40729680599249024150621323470 = 557940830126698960967415390*73 by decide, Nat.totient_mul (by decide : Nat.Coprime 557940830126698960967415390 73),
    Nat.totient_prime (by decide : Nat.Prime 73)]
  rw [show 557940830126698960967415390 = 7858321551080267055879090*71 by decide, Nat.totient_mul (by decide : Nat.Coprime 7858321551080267055879090 71),
    Nat.totient_prime (by decide : Nat.Prime 71)]
  rw [show 7858321551080267055879090 = 117288381359406970983270*67 by decide, Nat.totient_mul (by decide : Nat.Coprime 117288381359406970983270 67),
    Nat.totient_prime (by decide : Nat.Prime 67)]
  rw [show 117288381359406970983270 = 1922760350154212639070*61 by decide, Nat.totient_mul (by decide : Nat.Coprime 1922760350154212639070 61),
    Nat.totient_prime (by decide : Nat.Prime 61)]
  rw [show 1922760350154212639070 = 32589158477190044730*59 by decide, Nat.totient_mul (by decide : Nat.Coprime 32589158477190044730 59),
    Nat.totient_prime (by decide : Nat.Prime 59)]
  rw [show 32589158477190044730 = 614889782588491410*53 by decide, Nat.totient_mul (by decide : Nat.Coprime 614889782588491410 53),
    Nat.totient_prime (by decide : Nat.Prime 53)]
  rw [show 614889782588491410 = 13082761331670030*47 by decide, Nat.totient_mul (by decide : Nat.Coprime 13082761331670030 47),
    Nat.totient_prime (by decide : Nat.Prime 47)]
  rw [show 13082761331670030 = 304250263527210*43 by decide, Nat.totient_mul (by decide : Nat.Coprime 304250263527210 43),
    Nat.totient_prime (by decide : Nat.Prime 43)]
  rw [show 304250263527210 = 7420738134810*41 by decide, Nat.totient_mul (by decide : Nat.Coprime 7420738134810 41),
    Nat.totient_prime (by decide : Nat.Prime 41)]
  rw [show 7420738134810 = 200560490130*37 by decide, Nat.totient_mul (by decide : Nat.Coprime 200560490130 37),
    Nat.totient_prime (by decide : Nat.Prime 37)]
  rw [show 200560490130 = 6469693230*31 by decide, Nat.totient_mul (by decide : Nat.Coprime 6469693230 31),
    Nat.totient_prime (by decide : Nat.Prime 31)]
  rw [show 6469693230 = 223092870*29 by decide, Nat.totient_mul (by decide : Nat.Coprime 223092870 29),
    Nat.totient_prime (by decide : Nat.Prime 29)]
  rw [show 223092870 = 9699690*23 by decide, Nat.totient_mul (by decide : Nat.Coprime 9699690 23),
    Nat.totient_prime (by decide : Nat.Prime 23)]
  rw [show 9699690 = 510510*19 by decide, Nat.totient_mul (by decide : Nat.Coprime 510510 19),
    Nat.totient_prime (by decide : Nat.Prime 19)]
  rw [show 510510 = 30030*17 by decide, Nat.totient_mul (by decide : Nat.Coprime 30030 17),
    Nat.totient_prime (by decide : Nat.Prime 17)]
  rw [show 30030 = 2310*13 by decide, Nat.totient_mul (by decide : Nat.Coprime 2310 13),
    Nat.totient_prime (by decide : Nat.Prime 13)]
  rw [show 2310 = 210*11 by decide, Nat.totient_mul (by decide : Nat.Coprime 210 11),
    Nat.totient_prime (by decide : Nat.Prime 11)]
  rw [show 210 = 30*7 by decide, Nat.totient_mul (by decide : Nat.Coprime 30 7),
    Nat.totient_prime (by decide : Nat.Prime 7)]
  rw [show 30 = 6*5 by decide, Nat.totient_mul (by decide : Nat.Coprime 6 5),
    Nat.totient_prime (by decide : Nat.Prime 5)]
  rw [show 6 = 2*3 by decide, Nat.totient_mul (by decide : Nat.Coprime 2 3),
    Nat.totient_prime (by decide : Nat.Prime 3)]
  rw [Nat.totient_prime Nat.prime_two]

private theorem wheel_gap : 8*wheelTot+1 ≤ wheel := by decide +kernel
private theorem wheel_pos : 0 < wheel := by decide +kernel

private theorem prime_count_multiple (k : ℕ) (hk : 0 < k) :
    (Nat.primesLE (2*(wheel*k))).card ≤ wheel+wheelTot*(2*k+1) := by
  have hle : wheel ≤ 2*(wheel*k) := by
    have hh := Nat.le_mul_of_pos_right wheel hk
    omega
  let n := 2*(wheel*k)-wheel
  have hn : wheel+n=2*(wheel*k) := by dsimp [n]; omega
  have hbase := Nat.primeCounting_add_le (a:=wheel) (k:=wheel)
    (ne_of_gt wheel_pos) le_rfl n
  rw [hn, wheelTot_eq, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting] at hbase
  have hdiv : n/wheel ≤ 2*k := by
    have h : n/wheel ≤ (2*(wheel*k))/wheel :=
      Nat.div_le_div_right (Nat.sub_le _ _)
    rw [show 2*(wheel*k) = wheel*(2*k) by ring, Nat.mul_div_right _ wheel_pos] at h
    exact h
  have hsmall : (Nat.primesLE wheel).card ≤ wheel := by
    rw [Nat.primesLE_eq_filter_Icc_one]
    simpa using card_filter_le (s := Icc 1 wheel) (p := Nat.Prime)
  exact hbase.trans (Nat.add_le_add hsmall (Nat.mul_le_mul_left _ (by omega)))

private theorem covered_card (a X : ℕ) (ha : Squarefree a) :
    ((countedPrimes X).biUnion (hitSet a X)).card ≤
      2*(X/4)+2*(countedPrimes X).card := by
  calc
    _ ≤ ∑ p ∈ countedPrimes X, (hitSet a X p).card := Finset.card_biUnion_le
    _ ≤ ∑ p ∈ countedPrimes X, 2*(X/(p^2)+1) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hpm,hp3⟩ := mem_filter.mp hp
      exact hitSet_card a X p ha (Nat.prime_of_mem_primesLE hpm) hp3
    _ = 2*(∑ p ∈ countedPrimes X, X/(p^2))+2*(countedPrimes X).card := by
      simp only [mul_add,mul_one,sum_add_distrib,← Finset.mul_sum,sum_const,smul_eq_mul]
      ring
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ (odd_prime_floor_sum X)) _


private theorem outside_of_small_card (bad : Finset ℕ) {X T : ℕ}
    (h : (bad ∪ range T).card < (range X).card) :
    ∃ t : ℕ, t < X ∧ T ≤ t ∧ t ∉ bad := by
  obtain ⟨t,ht,hout⟩ := exists_mem_notMem_of_card_lt_card h
  simp only [mem_union, not_or, mem_range, not_lt] at hout
  exact ⟨t,mem_range.mp ht,hout.2,hout.1⟩

private theorem successor_of_not_covered (a B X t : ℕ) (ha : Squarefree a)
    (htLt : t<X) (hlt : a+B<t) (hnot : t ∉ (countedPrimes X).biUnion (hitSet a X)) :
    ∃ m : ℕ, B < m ∧ Squarefree m ∧ IsSquare (a+m) := by
  have htX := mem_range.mpr htLt
  have htPos : 0 < t := by omega
  have htBound : a+B < (2*t)^2 := by nlinarith
  let m := (2*t)^2-a
  have hmB : B < m := by dsimp [m]; omega
  have hsum : a+m=(2*t)^2 := by dsimp [m]; omega
  refine ⟨m,hmB,Nat.squarefree_iff_prime_squarefree.mpr ?_,?_⟩
  · intro p hp hd
    have hpCast : (m : ZMod (p^2)) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (by simpa [pow_two] using hd)
    have hroot : ((2 : ZMod (p^2))*(t : ZMod (p^2)))^2 = (a : ZMod (p^2)) := by
      have hh := congrArg (fun j : ℕ => (j : ZMod (p^2))) hsum
      push_cast at hh
      rw [hpCast,add_zero] at hh
      exact hh.symm
    by_cases he : p=2
    · subst p
      have hzero : (a : ZMod (2^2)) = 0 := by
        rw [← hroot, mul_pow, show (2 : ZMod (2^2))^2 = 0 by decide,zero_mul]
      exact (Nat.squarefree_iff_prime_squarefree.mp ha 2 Nat.prime_two)
        ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
    · have hpp : 3 ≤ p := by have := hp.two_le; omega
      have hp2 : p^2 ≤ m := Nat.le_of_dvd (by omega) (by simpa [pow_two] using hd)
      have hm0 : m ≤ (2*t)^2 := Nat.sub_le _ _
      have hpT : p ≤ 2*t := by
        by_contra! h
        have hbad := Nat.pow_lt_pow_left h (by decide : (2:ℕ) ≠ 0)
        omega
      have hpMem : p ∈ countedPrimes X :=
        mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega,hp⟩,hpp⟩
      have htMem : t ∈ hitSet a X p := mem_filter.mpr ⟨htX,hroot⟩
      exact hnot (mem_biUnion.mpr ⟨p,hpMem,htMem⟩)
  · exact ⟨2*t, by simpa only [pow_two] using hsum⟩

set_option maxRecDepth 20000 in
/-- A squarefree integer has arbitrarily large squarefree successors whose sum
with it is an even square. -/
theorem squarefree_successor (a B : ℕ) (ha : Squarefree a) :
    ∃ m : ℕ, B < m ∧ Squarefree m ∧ IsSquare (a+m) := by
  let T := a+B+2
  let K := 4*wheel+4*wheelTot+2*T+1
  let X := wheel*K
  have hK : 0 < K := by dsimp [K]; omega
  let excluded := (countedPrimes X).biUnion (hitSet a X) ∪ range T
  have hc : excluded.card ≤ 2*(X/4)+2*(wheel+wheelTot*(2*K+1))+T := by
    refine (card_union_le _ _).trans ?_
    rw [card_range]
    apply Nat.add_le_add_right
    refine (covered_card a X ha).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    refine (card_filter_le _ _).trans ?_
    exact prime_count_multiple K hK
  have hgap : 8*wheelTot*K+K ≤ X := by
    simpa only [X,Nat.add_mul,one_mul] using Nat.mul_le_mul_right K wheel_gap
  have h4 : 4*(X/4) ≤ X := Nat.mul_div_le _ _
  have hex : excluded.card < (range X).card := by
    rw [card_range]
    have hmul : 4*(wheel+wheelTot*(2*K+1)) =
      8*wheelTot*K+4*wheel+4*wheelTot := by ring
    have hKval : K=4*wheel+4*wheelTot+2*T+1 := rfl
    omega
  obtain ⟨t,htX,htT,hbad⟩ := outside_of_small_card ((countedPrimes X).biUnion (hitSet a X)) hex
  have hlt : a+B<t := by dsimp [T] at htT; omega
  exact successor_of_not_covered a B X t ha htX hlt hbad


end OMA.A076043Squarefree

namespace OMA.A076043Squarefree

open OMA.S_oeis_a076043

private theorem eligible_exists (used : Finset ℕ) (prev : ℕ) (hprev : Squarefree prev) :
    ∃ m, eligible used prev m := by
  obtain ⟨m,hm,hs,hsq⟩ := squarefree_successor prev (max 1 (used.sup id)) hprev
  refine ⟨m,lt_of_le_of_lt (le_max_left _ _) hm,hs,?_,hsq⟩
  intro hu
  have hsup : m ≤ used.sup id := Finset.le_sup (f := id) hu
  exact (not_lt_of_ge (hsup.trans (le_max_right _ _))) hm

private abbrev State := Finset ℕ × {m : ℕ // Squarefree m}

private noncomputable def nextState (s : State) : State := by
  classical
  let used := insert s.2.1 s.1
  let h := eligible_exists used s.2.1 s.2.2
  exact (used, ⟨Nat.find h, (Nat.find_spec h).2.1⟩)

private theorem nextState_spec (s : State) :
    eligible (insert s.2.1 s.1) s.2.1 (nextState s).2.1 ∧
      ∀ m, eligible (insert s.2.1 s.1) s.2.1 m → (nextState s).2.1 ≤ m := by
  classical
  let h := eligible_exists (insert s.2.1 s.1) s.2.1 s.2.2
  have hc : (nextState s).2.1 = Nat.find h := rfl
  rw [hc]
  exact ⟨Nat.find_spec h, fun m hm => Nat.find_min' h hm⟩

private noncomputable def state : ℕ → State
  | 0 => (∅, ⟨2, by decide +kernel⟩)
  | n+1 => nextState (state n)

private noncomputable def listing (n : ℕ) : ℕ := (state (n-1)).2.1

private theorem used_eq (n : ℕ) : (state n).1 = (Finset.Icc 1 n).image listing := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    have hi : Finset.Icc 1 (n+1) = insert (n+1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hi, Finset.image_insert, ← ih] <;> rfl

theorem greedy_exists : ∃ a : ℕ → ℕ, IsGreedy a := by
  refine ⟨listing, rfl, ?_⟩
  intro n hn
  let s := state (n-1)
  have hstep : state n = nextState s := calc
    state n = state (n-1+1) := congrArg state (Nat.sub_add_cancel hn).symm
    _ = _ := rfl
  have hused : (Finset.Icc 1 n).image listing = insert s.2.1 s.1 := by
    rw [← used_eq, hstep]
    rfl
  have hnext : listing (n+1) = (nextState s).2.1 := by
    simp only [listing,Nat.add_sub_cancel,hstep]
  rw [hused, hnext]
  exact nextState_spec s

end OMA.A076043Squarefree

theorem OMA.solution : OMA.R_oeis_a076043_R1.H1 := OMA.A076043Squarefree.greedy_exists

