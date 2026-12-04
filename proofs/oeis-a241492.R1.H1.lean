import OMAReductions.R_oeis_a241492_R1

/-!
A finite certificate for primitive roots of the form `k * (k + 1)` modulo
the primes between 7 and 1000. The search uses candidates `k ≤ 12` and
checks disjoint blocks with modular exponentiation by repeated squaring.
-/

private theorem pow_eq_one_iff_mod {p : ℕ} (hp : 1 < p) (a n : ℕ) :
    (a : ZMod p) ^ n = 1 ↔ a ^ n % p = 1 := by
  simpa only [Nat.cast_pow, Nat.cast_one, Nat.mod_eq_of_lt hp] using
    ZMod.natCast_eq_natCast_iff' (a ^ n) 1 p

private def modPower (a p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % p
  | f + 1, n =>
    let t := modPower a p f (n / 2)
    (t * t * a ^ (n % 2)) % p

private theorem modPower_eq (a p f n : ℕ) (hn : n < 2 ^ f) :
    modPower a p f n = a ^ n % p := by
  induction f generalizing n with
  | zero =>
    have hn₀ : n = 0 := by simpa using hn
    simp [modPower, hn₀]
  | succ f ih =>
    rw [pow_succ] at hn
    have hhalf : n / 2 < 2 ^ f := by omega
    have hsplit : n / 2 + n / 2 + n % 2 = n := by omega
    rw [modPower, ih _ hhalf]
    have hm (u v : ℕ) : (u % p * (v % p)) % p = (u * v) % p :=
      (Nat.mul_mod u v p).symm
    let t := a ^ (n / 2)
    change (t % p * (t % p) * a ^ (n % 2)) % p = _
    calc
      _ = (t * t * a ^ (n % 2)) % p := by
        rw [Nat.mul_mod (t % p * (t % p)) (a ^ (n % 2)) p, hm t t,
          ← Nat.mul_mod (t * t) (a ^ (n % 2)) p]
      _ = a ^ n % p := by rw [show t = a ^ (n / 2) from rfl, ← pow_add, ← pow_add, hsplit]

private def tests (p k : ℕ) : Bool :=
  let a := k * (k + 1)
  decide (a < p) && (decide (modPower a p 10 (p - 1) = 1) &&
    (p - 1).primeFactorsList.all fun q => decide (modPower a p 10 ((p - 1) / q) ≠ 1))

private def chunkOK (index : ℕ) : Bool :=
  (List.range 100).all fun r =>
    let p := 100 * index + r
    if 7 < p ∧ p ≤ 1000 ∧ p.minFac = p then (List.range 13).any (tests p) else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk0 : chunkOK 0 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk1 : chunkOK 1 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk2 : chunkOK 2 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk3 : chunkOK 3 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk4 : chunkOK 4 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk5 : chunkOK 5 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk6 : chunkOK 6 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk7 : chunkOK 7 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk8 : chunkOK 8 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk9 : chunkOK 9 = true := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem chunk10 : chunkOK 10 = true := by decide +kernel

private theorem certificate (i : ℕ) (hi : i ≤ 10) : chunkOK i = true := by
  interval_cases i
  · exact chunk0
  · exact chunk1
  · exact chunk2
  · exact chunk3
  · exact chunk4
  · exact chunk5
  · exact chunk6
  · exact chunk7
  · exact chunk8
  · exact chunk9
  · exact chunk10

theorem OMA.solution : OMA.R_oeis_a241492_R1.H1 := by
  intro p hp hpprime hsmall
  have hpone : 1 < p := by omega
  have hfuel : p - 1 < 2 ^ 10 := by omega
  have hc := certificate (p / 100) (by omega)
  unfold chunkOK at hc
  have hpcheck := List.all_eq_true.mp hc (p % 100) (List.mem_range.mpr (by omega))
  dsimp only at hpcheck
  have hsplit : 100 * (p / 100) + p % 100 = p := by omega
  rw [hsplit, if_pos ⟨hsmall, hp, hpprime.minFac_eq⟩] at hpcheck
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp hpcheck
  simp only [tests, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hk
  obtain ⟨hlt, hpow, hproper⟩ := hk
  rw [modPower_eq _ _ _ _ hfuel] at hpow
  refine ⟨k, hlt, ?_⟩
  change orderOf (((k * (k + 1) : ℕ) : ZMod p)) = p - 1
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · exact (pow_eq_one_iff_mod hpone _ _).mpr hpow
  · intro q hq hd h
    have hqmem : q ∈ (p - 1).primeFactorsList :=
      (Nat.mem_primeFactorsList (by omega)).mpr ⟨hq, hd⟩
    have havoid := hproper q hqmem
    rw [modPower_eq _ _ _ _ ((Nat.div_le_self _ _).trans_lt hfuel)] at havoid
    exact havoid ((pow_eq_one_iff_mod hpone _ _).mp h)
