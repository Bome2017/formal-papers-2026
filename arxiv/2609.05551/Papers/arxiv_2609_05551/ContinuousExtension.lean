module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Jolissaint, Kenichi Takemura, "A Mean
   Value Property in Powers of the Natural Square", arXiv:2609.05551 (v1),
   https://arxiv.org/abs/2609.05551v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2609_05551.RotationOrbit

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Continuous Extensions, Rotated Squares, and Classical Harmonicity

This module formalizes the continuous extension results, geometric and analytic remarks, and
concrete matrix examples of `arXiv:2609.05551v1`:

1. **Corollary 7**: Mean-value property of the continuous extension
   $\widetilde{M}$ over the four vertices $(m + p, m + q)$, $(m - q, m + p)$, $(m - p, m - q)$,
   $(m + q, m - p)$ of an arbitrarily oriented square of side length $\sqrt{2(p^2 + q^2)}$
   centered at $(m, m)$, together with the identification $\widetilde{M}(m, m) = M_{m,m}$ when
   $n$ is odd.
2. **Remark 10**: Extension of the grid rotation-orbit sum identity to
   even (and arbitrary) $n$ via the virtual center value $\widetilde{M}(m, m)$ at
   $m = (n - 1) / 2$.
3. **Remark 3**: Classical harmonicity $\Delta \widetilde{M} = 0$, polar-coordinate
   decomposition around $(a, b)$, and the harmonic counterexample
   $f(x, y) = \mathrm{Re}((x + i y)^4) = x^4 - 6 x^2 y^2 + y^4$.
4. **Sections 1–2**: Explicit orbit-sum and ring-sum verifications for $\mathbf{A}_3$,
   $\mathbf{A}_3^2$, and $\mathbf{A}_5$.

## Main declarations

- `Papers.arxiv_2609_05551.bilinPoly_rot_mean`: four-vertex square mean-value identity for
  `bilinPoly`.
- `Papers.arxiv_2609_05551.continuousExtension_rot_mean`: Corollary 7 for `continuousExtension`.
- `Papers.arxiv_2609_05551.rotatedSquare_sideLength`: Euclidean side length
  $\sqrt{2(p^2 + q^2)}$ of the rotated square.
- `Papers.arxiv_2609_05551.continuousExtension_grid_orbitSum`: Remark 10 for arbitrary $n$,
  including even $n$.
- `Papers.arxiv_2609_05551.bilinPoly_laplacian_eq_zero`: $\Delta \widetilde{M} = 0$.
- `Papers.arxiv_2609_05551.harmonicCounterexample`: $f(x, y) = x^4 - 6 x^2 y^2 + y^4$
  satisfying $\Delta f = 0$ while failing the four-vertex square mean-value property.

## Source correspondence

- `MeanPropertySquaresPJ_v3.tex` (`arXiv:2609.05551v1`), Section 1 ($\mathbf{A}_3$ and
  $\mathbf{A}_3^2$), Section 2 ($\mathbf{A}_5$), Section 3 (Remark 3), Section 4
  (Corollary `\label{cor:square}`), and Section 5 (Remark `\label{rem:even}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_05551

/-- Algebraic four-vertex square mean-value identity for `bilinPoly`: for any center $(m, m)$
and displacement $(p, q)$ over a field $K$ of characteristic zero, the average of `bilinPoly`
over $(m + p, m + q), (m - q, m + p), (m - p, m - q), (m + q, m - p)$ equals its value at
$(m, m)$. -/
theorem bilinPoly_rot_mean {K : Type*} [Field K] [CharZero K] (α β γ δ m p q : K) :
    (1 / (4 : K)) *
      (bilinPoly α β γ δ (m + p) (m + q) +
       bilinPoly α β γ δ (m - q) (m + p) +
       bilinPoly α β γ δ (m - p) (m - q) +
       bilinPoly α β γ δ (m + q) (m - p)) =
      bilinPoly α β γ δ m m := by
  simp only [bilinPoly_apply]
  ring

/-- Mean-value property over an arbitrary rotated square: for any real harmonic $n \times n$
matrix $M$, $m = (n - 1) / 2$, and real numbers $p, q$, the average of $\widetilde{M}$ at
$(m + p, m + q), (m - q, m + p), (m - p, m - q), (m + q, m - p)$ equals $\widetilde{M}(m, m)$. -/
theorem continuousExtension_rot_mean {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : IsHarmonic M)
    (p q : ℝ) :
    let m : ℝ := ((n : ℝ) - 1) / 2
    (1 / (4 : ℝ)) *
      (continuousExtension M hM (m + p) (m + q) +
       continuousExtension M hM (m - q) (m + p) +
       continuousExtension M hM (m - p) (m - q) +
       continuousExtension M hM (m + q) (m - p)) =
      continuousExtension M hM m m := by
  intro m
  rcases continuousExtension_exists_bilinPoly M hM with ⟨α, β, γ, δ, hce⟩
  simp only [hce]
  exact bilinPoly_rot_mean α β γ δ m p q

/-- When $n$ is odd, the real center $m = ((n : \mathbb{R}) - 1) / 2$ coincides with
`(gridCenter hn : ℝ)` and $\widetilde{M}(m, m) = M_{m,m}$. -/
theorem continuousExtension_center_of_odd {n : ℕ} (hn : Odd n) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsHarmonic M) :
    continuousExtension M hM (((n : ℝ) - 1) / 2) (((n : ℝ) - 1) / 2) =
      M (gridCenter hn) (gridCenter hn) := by
  have hm2 : 2 * (gridCenter hn : ℕ) = n - 1 := gridCenter_two_mul hn
  have hn1 : 1 ≤ n := by
    rcases hn with ⟨t, rfl⟩
    omega
  have hm_real : ((n : ℝ) - 1) / 2 = ((gridCenter hn : ℕ) : ℝ) := by
    have hnat : ((2 * (gridCenter hn : ℕ) : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hm2
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn1, Nat.cast_one] at hnat
    linarith
  rw [hm_real, continuousExtension_apply_fin]

/-- Euclidean side length of the square with vertices
$(m + p, m + q), (m - q, m + p), (m - p, m - q), (m + q, m - p)$ equals
$\sqrt{2(p^2 + q^2)}$. -/
theorem rotatedSquare_sideLength (m p q : ℝ) :
    Real.sqrt (((m - q) - (m + p)) ^ 2 + ((m + p) - (m + q)) ^ 2) =
      Real.sqrt (2 * (p ^ 2 + q ^ 2)) := by
  congr 1
  ring

/-- Virtual center orbit-sum identity for arbitrary $n$ (including even $n$): for any
$n \times n$ real harmonic matrix $M$, $m = ((n : \mathbb{R}) - 1) / 2$, and any indices
$i, j \in \mathrm{Fin}\;n$,
$\widetilde{M}(i, j) + \widetilde{M}(j, n - 1 - i) + \widetilde{M}(n - 1 - i, n - 1 - j) +
\widetilde{M}(n - 1 - j, i) = 4\,\widetilde{M}(m, m)$. -/
theorem continuousExtension_grid_orbitSum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsHarmonic M) (i j : Fin n) :
    let m : ℝ := ((n : ℝ) - 1) / 2
    continuousExtension M hM (i.1 : ℝ) (j.1 : ℝ) +
    continuousExtension M hM (j.1 : ℝ) ((n - 1 - i.1 : ℕ) : ℝ) +
    continuousExtension M hM ((n - 1 - i.1 : ℕ) : ℝ) ((n - 1 - j.1 : ℕ) : ℝ) +
    continuousExtension M hM ((n - 1 - j.1 : ℕ) : ℝ) (i.1 : ℝ) =
      4 * continuousExtension M hM m m := by
  intro m
  have hn1 : 1 ≤ n := by
    have := i.2
    omega
  have hi : ((n - 1 - i.1 : ℕ) : ℝ) + (i.1 : ℝ) = 2 * m := by
    have hnat : (n - 1 - i.1) + i.1 = n - 1 := by omega
    have hcast : (((n - 1 - i.1) + i.1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_add, Nat.cast_sub hn1, Nat.cast_one] at hcast
    dsimp only [m]
    linarith
  have hj : ((n - 1 - j.1 : ℕ) : ℝ) + (j.1 : ℝ) = 2 * m := by
    have hnat : (n - 1 - j.1) + j.1 = n - 1 := by omega
    have hcast : (((n - 1 - j.1) + j.1 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_add, Nat.cast_sub hn1, Nat.cast_one] at hcast
    dsimp only [m]
    linarith
  rcases continuousExtension_exists_bilinPoly M hM with ⟨α, β, γ, δ, hce⟩
  simp only [hce, bilinPoly_apply]
  set ir : ℝ := (i.1 : ℝ)
  set jr : ℝ := (j.1 : ℝ)
  set ir' : ℝ := ((n - 1 - i.1 : ℕ) : ℝ)
  set jr' : ℝ := ((n - 1 - j.1 : ℕ) : ℝ)
  calc
    (α * ir * jr + β * ir + γ * jr + δ) +
        (α * jr * ir' + β * jr + γ * ir' + δ) +
        (α * ir' * jr' + β * ir' + γ * jr' + δ) +
        (α * jr' * ir + β * jr' + γ * ir + δ)
      = α * (ir' + ir) * (jr' + jr) +
        β * ((ir' + ir) + (jr' + jr)) +
        γ * ((jr' + jr) + (ir' + ir)) + 4 * δ := by ring
    _ = α * (2 * m) * (2 * m) +
        β * (2 * m + 2 * m) +
        γ * (2 * m + 2 * m) + 4 * δ := by rw [hi, hj]
    _ = 4 * (α * m * m + β * m + γ * m + δ) := by ring

/-! ### Remark 3: Classical Harmonicity, Polar Expansion, and Counterexample -/

private lemma deriv_affine (c d x : ℝ) :
    deriv (fun t ↦ c * t + d) x = c := by
  have h1 : HasDerivAt (fun t ↦ c * t) (c * 1) x := (hasDerivAt_id x).const_mul c
  have h2 : HasDerivAt (fun t ↦ c * t + d) c x := by
    simpa using h1.add_const d
  exact h2.deriv

/-- Second partial derivative of $f(x, y) = \alpha x y + \beta x + \gamma y + \delta$ with
respect to $x$ vanishes identically. -/
theorem bilinPoly_deriv_x_two (α β γ δ x y : ℝ) :
    deriv (fun u ↦ deriv (fun t ↦ bilinPoly α β γ δ t y) u) x = 0 := by
  have hfirst : (fun u ↦ deriv (fun t ↦ bilinPoly α β γ δ t y) u) =
      fun _ ↦ α * y + β := by
    ext u
    have heq : (fun t ↦ bilinPoly α β γ δ t y) = fun t ↦ (α * y + β) * t + (γ * y + δ) := by
      ext t
      simp only [bilinPoly_apply]
      ring
    rw [heq, deriv_affine]
  rw [hfirst]
  exact deriv_const x (α * y + β)

/-- Second partial derivative of $f(x, y) = \alpha x y + \beta x + \gamma y + \delta$ with
respect to $y$ vanishes identically. -/
theorem bilinPoly_deriv_y_two (α β γ δ x y : ℝ) :
    deriv (fun v ↦ deriv (fun t ↦ bilinPoly α β γ δ x t) v) y = 0 := by
  have hfirst : (fun v ↦ deriv (fun t ↦ bilinPoly α β γ δ x t) v) =
      fun _ ↦ α * x + γ := by
    ext v
    have heq : (fun t ↦ bilinPoly α β γ δ x t) = fun t ↦ (α * x + γ) * t + (β * x + δ) := by
      ext t
      simp only [bilinPoly_apply]
      ring
    rw [heq, deriv_affine]
  rw [hfirst]
  exact deriv_const y (α * x + γ)

/-- Classical harmonicity: $f(x, y) = \alpha x y + \beta x + \gamma y + \delta$ satisfies
Laplace's equation $\Delta f = \partial_x^2 f + \partial_y^2 f = 0$ everywhere on $\mathbb{R}^2$. -/
theorem bilinPoly_laplacian_eq_zero (α β γ δ x y : ℝ) :
    deriv (fun u ↦ deriv (fun t ↦ bilinPoly α β γ δ t y) u) x +
      deriv (fun v ↦ deriv (fun t ↦ bilinPoly α β γ δ x t) v) y = 0 := by
  rw [bilinPoly_deriv_x_two, bilinPoly_deriv_y_two, add_zero]

/-- Polar expansion of `bilinPoly` around $(a, b)$:
$f(a + r\cos\theta, b + r\sin\theta) = f(a, b) + (\alpha b + \beta) r\cos\theta +
(\alpha a + \gamma) r\sin\theta + \frac{\alpha r^2}{2}\sin(2\theta)$. -/
theorem bilinPoly_polar (α β γ δ a b r θ : ℝ) :
    bilinPoly α β γ δ (a + r * Real.cos θ) (b + r * Real.sin θ) =
      bilinPoly α β γ δ a b +
      (α * b + β) * r * Real.cos θ +
      (α * a + γ) * r * Real.sin θ +
      (α * r ^ 2 / 2) * Real.sin (2 * θ) := by
  simp only [bilinPoly_apply, Real.sin_two_mul]
  ring

/-- Quarter-turn polar sum cancellation: summing $f(a + r\cos\theta, b + r\sin\theta)$ over
$\theta, \theta + \pi/2, \theta + \pi, \theta + 3\pi/2$ yields $4 f(a, b)$. -/
theorem bilinPoly_polar_four_sum (α β γ δ a b r θ : ℝ) :
    bilinPoly α β γ δ (a + r * Real.cos θ) (b + r * Real.sin θ) +
    bilinPoly α β γ δ (a + r * Real.cos (θ + Real.pi / 2))
      (b + r * Real.sin (θ + Real.pi / 2)) +
    bilinPoly α β γ δ (a + r * Real.cos (θ + Real.pi))
      (b + r * Real.sin (θ + Real.pi)) +
    bilinPoly α β γ δ (a + r * Real.cos (θ + 3 * Real.pi / 2))
      (b + r * Real.sin (θ + 3 * Real.pi / 2)) =
      4 * bilinPoly α β γ δ a b := by
  have h3 : θ + 3 * Real.pi / 2 = (θ + Real.pi) + Real.pi / 2 := by ring
  rw [h3]
  simp only [Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_add_pi, Real.sin_add_pi, bilinPoly_apply]
  ring

/-- The harmonic polynomial $f(x, y) = \mathrm{Re}((x + i y)^4) = x^4 - 6 x^2 y^2 + y^4$
from Remark 3. -/
@[expose] def harmonicCounterexample (x y : ℝ) : ℝ :=
  x ^ 4 - 6 * x ^ 2 * y ^ 2 + y ^ 4

/-- `harmonicCounterexample` is classically harmonic ($\Delta f = 0$ on $\mathbb{R}^2$). -/
theorem harmonicCounterexample_laplacian (x y : ℝ) :
    deriv (fun u ↦ deriv (fun t ↦ harmonicCounterexample t y) u) x +
      deriv (fun v ↦ deriv (fun t ↦ harmonicCounterexample x t) v) y = 0 := by
  have hx1 : (fun u ↦ deriv (fun t ↦ harmonicCounterexample t y) u) =
      fun u ↦ 4 * u ^ 3 - 12 * y ^ 2 * u := by
    ext u
    have hd : HasDerivAt (fun t ↦ harmonicCounterexample t y)
        (4 * u ^ 3 - 12 * y ^ 2 * u) u := by
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * u ^ 3) u := by
        simpa using (hasDerivAt_pow 4 u)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u)
      have hmid : HasDerivAt (fun t : ℝ ↦ 6 * t ^ 2 * y ^ 2) (6 * (2 * u) * y ^ 2) u :=
        (h2.const_mul 6).mul_const (y ^ 2)
      convert (h4.sub hmid).add_const (y ^ 4) using 1
      · ext t
        simp only [harmonicCounterexample, Pi.sub_apply]
      · ring
    exact hd.deriv
  have hx2 : deriv (fun u ↦ deriv (fun t ↦ harmonicCounterexample t y) u) x =
      12 * x ^ 2 - 12 * y ^ 2 := by
    rw [hx1]
    have hd : HasDerivAt (fun u : ℝ ↦ 4 * u ^ 3 - 12 * y ^ 2 * u)
        (12 * x ^ 2 - 12 * y ^ 2) x := by
      have h3 : HasDerivAt (fun u : ℝ ↦ u ^ 3) (3 * x ^ 2) x := by
        simpa using (hasDerivAt_pow 3 x)
      have h1 : HasDerivAt (fun u : ℝ ↦ 12 * y ^ 2 * u) (12 * y ^ 2 * 1) x :=
        (hasDerivAt_id x).const_mul (12 * y ^ 2)
      convert (h3.const_mul 4).sub h1 using 1
      ring
    exact hd.deriv
  have hy1 : (fun v ↦ deriv (fun t ↦ harmonicCounterexample x t) v) =
      fun v ↦ -12 * x ^ 2 * v + 4 * v ^ 3 := by
    ext v
    have hd : HasDerivAt (fun t ↦ harmonicCounterexample x t)
        (-12 * x ^ 2 * v + 4 * v ^ 3) v := by
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * v) v := by
        simpa using (hasDerivAt_pow 2 v)
      have h4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * v ^ 3) v := by
        simpa using (hasDerivAt_pow 4 v)
      have hmid : HasDerivAt (fun t : ℝ ↦ 6 * x ^ 2 * t ^ 2) (6 * x ^ 2 * (2 * v)) v :=
        h2.const_mul (6 * x ^ 2)
      convert ((hasDerivAt_const v (x ^ 4)).sub hmid).add h4 using 1
      · ext t
        simp only [harmonicCounterexample, Pi.add_apply, Pi.sub_apply]
      · ring
    exact hd.deriv
  have hy2 : deriv (fun v ↦ deriv (fun t ↦ harmonicCounterexample x t) v) y =
      -12 * x ^ 2 + 12 * y ^ 2 := by
    rw [hy1]
    have hd : HasDerivAt (fun v : ℝ ↦ -12 * x ^ 2 * v + 4 * v ^ 3)
        (-12 * x ^ 2 + 12 * y ^ 2) y := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -12 * x ^ 2 * v) (-12 * x ^ 2 * 1) y :=
        (hasDerivAt_id y).const_mul (-12 * x ^ 2)
      have h3 : HasDerivAt (fun v : ℝ ↦ v ^ 3) (3 * y ^ 2) y := by
        simpa using (hasDerivAt_pow 3 y)
      convert h1.add (h3.const_mul 4) using 1
      ring
    exact hd.deriv
  rw [hx2, hy2]
  ring

/-- `harmonicCounterexample` fails the four-vertex square mean-value property at $(0, 0)$ for
$(p, q) = (1, 0)$: the average over $(1, 0), (0, 1), (-1, 0), (0, -1)$ is $1 \ne 0 = f(0, 0)$. -/
theorem harmonicCounterexample_four_vertex_mean_ne :
    (1 / (4 : ℝ)) *
      (harmonicCounterexample 1 0 + harmonicCounterexample 0 1 +
       harmonicCounterexample (-1) 0 + harmonicCounterexample 0 (-1)) ≠
      harmonicCounterexample 0 0 := by
  simp only [harmonicCounterexample]
  norm_num

/-! ### Concrete Natural Square Computations ($\mathbf{A}_3$, $\mathbf{A}_3^2$, $\mathbf{A}_5$) -/

/-- Center entry $(\mathbf{A}_3)_{1,1} = 5$. -/
theorem naturalSquare_three_center :
    naturalSquare 3 ℤ ⟨1, by omega⟩ ⟨1, by omega⟩ = 5 := by
  decide

/-- Corner orbit sum of $\mathbf{A}_3$: $1 + 3 + 9 + 7 = 20 = 4 \times 5$. -/
theorem naturalSquare_three_corners :
    orbitSum (naturalSquare 3 ℤ) ⟨0, by omega⟩ ⟨0, by omega⟩ = 20 := by
  decide

/-- Edge-midpoint orbit sum of $\mathbf{A}_3$: $2 + 6 + 8 + 4 = 20 = 4 \times 5$. -/
theorem naturalSquare_three_edges :
    orbitSum (naturalSquare 3 ℤ) ⟨0, by omega⟩ ⟨1, by omega⟩ = 20 := by
  decide

/-- Eight-neighbor ring sum of $\mathbf{A}_3$: $\sum_{(i, j) \in C_1} (\mathbf{A}_3)_{i,j} = 40$. -/
theorem naturalSquare_three_neighbors :
    ∑ p ∈ squareRing 3 1 (by decide) (by omega), naturalSquare 3 ℤ p.1 p.2 = 40 := by
  rw [(isHarmonic_naturalSquare 3 ℤ).sum_squareRing (by decide) (by omega) (by omega)]
  decide

/-- Center entry $(\mathbf{A}_3^2)_{1,1} = 81$. -/
theorem naturalSquare_three_sq_center :
    (naturalSquare 3 ℤ ^ 2) ⟨1, by omega⟩ ⟨1, by omega⟩ = 81 := by
  decide

/-- Corner orbit sum of $\mathbf{A}_3^2$: $30 + 42 + 150 + 102 = 324 = 4 \times 81$. -/
theorem naturalSquare_three_sq_corners :
    orbitSum (naturalSquare 3 ℤ ^ 2) ⟨0, by omega⟩ ⟨0, by omega⟩ = 324 := by
  decide

/-- Edge-midpoint orbit sum of $\mathbf{A}_3^2$: $36 + 96 + 126 + 66 = 324 = 4 \times 81$. -/
theorem naturalSquare_three_sq_edges :
    orbitSum (naturalSquare 3 ℤ ^ 2) ⟨0, by omega⟩ ⟨1, by omega⟩ = 324 := by
  decide

/-- Center entry $(\mathbf{A}_5)_{2,2} = 13$. -/
theorem naturalSquare_five_center :
    naturalSquare 5 ℤ ⟨2, by omega⟩ ⟨2, by omega⟩ = 13 := by
  decide

/-- Outer ring sum of $\mathbf{A}_5$:
$\sum_{(i, j) \in C_2} (\mathbf{A}_5)_{i,j} = 208 = 16 \times 13$. -/
theorem naturalSquare_five_ring2_sum :
    ∑ p ∈ squareRing 5 2 (by decide) (by omega), naturalSquare 5 ℤ p.1 p.2 = 208 := by
  rw [(isHarmonic_naturalSquare 5 ℤ).sum_squareRing (by decide) (by omega) (by omega)]
  decide

end Papers.arxiv_2609_05551
