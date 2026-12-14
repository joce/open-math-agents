import Mathlib

/-!
# balls in arrangements of hyperplanes

Source: https://mathoverflow.net/questions/60518
Credit: @joce

The source quotes a theorem of Aronov, Naiman, Pach and Sharir (An invariant property of balls in
arrangements of hyperplanes, Discrete Comput. Geom. 10 (1993), 421-425) and asks what related
results are known. The theorem, in the words of the source: let H be a collection of n hyperplanes
in d-space in general position. For each tuple of d+1 hyperplanes of H, consider the open ball
inscribed in the simplex that they form. Let B_k be the number of such balls intersected by
exactly k hyperplanes, for k = 0, 1, ..., n-d-1. Then B_k = binomial(n-k-1, d).

This file states that theorem, for every d, every n and every k in the stated range.

Conventions chosen here.

* The i-th hyperplane is `hyperplane (a i) (b i)`, the set of x with inner (a i) x = b i, where
  a i is a unit vector. Every hyperplane has such an equation, so this loses nothing.
* General position (the source does not spell it out) is read as the three usual conditions:
  the normals of any d of the hyperplanes are linearly independent (so any d of them meet in
  exactly one point); no d+1 of them have a common point (so any d+1 of them bound a simplex);
  no ball is tangent to d+2 of them. The third condition cannot be dropped: four tangent lines
  to one circle, no two parallel and no three through a point, form four triangles, and no
  open inscribed disc of these meets the fourth line, so B_0 = 4 and B_1 = 0, not 3 and 1.
* The simplex formed by d+1 of the hyperplanes is the closure of the one bounded region that
  they cut out of space. So the open ball of centre c and radius r is inscribed in it when
  r > 0, each of the d+1 hyperplanes is at distance exactly r from c, and the region of c (the
  points strictly on the same side as c of each of the d+1 hyperplanes) is bounded.
* A hyperplane intersects an open ball when the two sets have a common point. The d+1
  hyperplanes that define a ball are tangent to it and do not intersect it.
* B_k counts the sets T of d+1 indices whose inscribed ball meets exactly k of the n
  hyperplanes. The range k <= n-d-1 is written k + d + 1 <= n to avoid natural subtraction.

Not stated: the soft parts of the question (whether the cases d = 2, 3 were known earlier,
related problems, the link with cell decompositions).
-/

namespace OMA.S_mo_60518

/-- The hyperplane of `d`-space with normal vector `a` and offset `b`. -/
def hyperplane {d : ℕ} (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | inner ℝ a x = b}

/-- General position of the hyperplanes `hyperplane (a i) (b i)`: any `d` normals are linearly
independent, no `d + 1` of the hyperplanes have a common point, and no ball is tangent to
`d + 2` of them. -/
def GeneralPosition {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ) : Prop :=
  (∀ S : Finset (Fin n), S.card = d → LinearIndependent ℝ (fun i : S => a i)) ∧
  (∀ S : Finset (Fin n), S.card = d + 1 → ¬ ∃ x, ∀ i ∈ S, x ∈ hyperplane (a i) (b i)) ∧
  (∀ S : Finset (Fin n), S.card = d + 2 →
    ¬ ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ),
      0 < r ∧ ∀ i ∈ S, Metric.infDist c (hyperplane (a i) (b i)) = r)

/-- The open ball of centre `c` and radius `r` is inscribed in the simplex formed by the
hyperplanes with index in `T`: it is tangent to each of them, and the region of `c` (the points
strictly on the same side as `c` of each of these hyperplanes) is bounded. -/
def IsInscribedBall {d n : ℕ} (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ)
    (T : Finset (Fin n)) (c : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i ∈ T, Metric.infDist c (hyperplane (a i) (b i)) = r) ∧
    Bornology.IsBounded
      {x : EuclideanSpace ℝ (Fin d) | ∀ i ∈ T, 0 < (inner ℝ (a i) x - b i) * (inner ℝ (a i) c - b i)}

theorem main : ∀ (d n : ℕ) (a : Fin n → EuclideanSpace ℝ (Fin d)) (b : Fin n → ℝ),
    (∀ i, ‖a i‖ = 1) → GeneralPosition a b → ∀ k : ℕ, k + d + 1 ≤ n →
    Set.ncard {T : Finset (Fin n) | T.card = d + 1 ∧
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), IsInscribedBall a b T c r ∧
        Set.ncard {i : Fin n | (hyperplane (a i) (b i) ∩ Metric.ball c r).Nonempty} = k} =
      (n - k - 1).choose d := by
  sorry

end OMA.S_mo_60518
