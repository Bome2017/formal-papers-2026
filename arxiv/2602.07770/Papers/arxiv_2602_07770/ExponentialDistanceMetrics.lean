module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Kunisch, Donato Vásquez-Varas,
   "Structure Preserving Approximation of Semiconcave Functions", arXiv:2602.07770 (v2),
   https://arxiv.org/abs/2602.07770. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07770.ExponentialDistance

/-!
# Numerical Grid Metrics for the Exponential Distance Problem (`Section 5.3`)

Formalization in Lean with standard Lean axioms of the discrete grid error metrics from
Section 5.3 (`subsec:numexp`, lines 1514–1630; metric definitions at lines 1518–1525) of
*Structure Preserving Approximation of Semiconcave Functions* (`arXiv:2602.07770v2`), together with
the literal `D_C` normalization contrast:

* `expDistGrid`: uniform `(N + 1) × (N + 1)` grid `X` on `[-1, 1]^2` (`N = 1000` in the paper).
* `expDistGridActive`: active-region grid subset `X ∩ Ω_δ` (`closure Ω` for `δ = 0`,
  `marginActiveSet (expDistDomain 2) (expDistPhi 2) δ` for `δ ≠ 0`).
* `gridMetricCLiteral`, `gridMetricC`, `gridMetricW1`, `gridMetricWInf`, `gridMetricH1`,
  `gridMetricHInf`: discrete approximation and HJB residual metrics.
* `gridMetricCLiteral_offset_tendsto_zero`: witnesses that the literal `1 / |X ∩ Ω_δ|` prefactor on
  line 1519 drives `gridMetricCLiteral N (v_2 + 1) 0` to `0` as `N → ∞`, whereas the unaveraged
  supremum `gridMetricC N (v_2 + 1) 0` equals `1` for every `N ≥ 1`.

## Main declarations

* `Papers.«arxiv-2602.07770».expDistGrid`
* `Papers.«arxiv-2602.07770».expDistGridActive`
* `Papers.«arxiv-2602.07770».gridMetricCLiteral`
* `Papers.«arxiv-2602.07770».gridMetricC`
* `Papers.«arxiv-2602.07770».gridMetricW1`
* `Papers.«arxiv-2602.07770».gridMetricWInf`
* `Papers.«arxiv-2602.07770».gridMetricH1`
* `Papers.«arxiv-2602.07770».gridMetricHInf`
* `Papers.«arxiv-2602.07770».gridMetricCLiteral_offset_tendsto_zero`

## Source correspondence

Corresponds to Section 5.3 (`subsec:numexp`, lines 1514–1630; metric definitions at
lines 1518–1525) of `main.tex` (`arXiv:2602.07770v2`).

## Formalization notes

* Line 1519 defines `D_C(u, δ) = (1 / |X ∩ Ω_δ|) max_{x ∈ X ∩ Ω_δ} |v_d(x) - u(x)|` with a
  spurious `1 / |X ∩ Ω_δ|` factor compared to `D_{W∞}` and `D_{H∞}` (lines 1521, 1525);
  `gridMetricC` formalizes the unaveraged maximum over `X ∩ Ω_δ`, while `gridMetricCLiteral` and
  `gridMetricCLiteral_offset_tendsto_zero` witness that the `1 / |X ∩ Ω_δ|` factor drives the
  literal formula to `0` on `u = v_2 + 1`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_07770

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### Section 5.3: Numerical grid error metrics -/

section GridMetrics

/-- Uniform `(N + 1) × (N + 1)` grid `X = {(x_i, y_j)}_{i,j=0}^N` on `[-1, 1]^2` (`N = 1000` in
Section 5.3, line 1518). -/
def expDistGrid (N : ℕ) : Finset (EuclideanSpace ℝ (Fin 2)) :=
  (Finset.univ : Finset (Fin (N + 1) × Fin (N + 1))).image fun ij ↦
    WithLp.toLp 2 ![(-1 : ℝ) + 2 * (ij.1.1 : ℝ) / (N : ℝ),
      (-1 : ℝ) + 2 * (ij.2.1 : ℝ) / (N : ℝ)]

/-- Subset of `expDistGrid N` belonging to the `δ`-margin active region (`closure Ω` for `δ = 0`,
`marginActiveSet (expDistDomain 2) (expDistPhi 2) δ` for `δ ≠ 0`). -/
def expDistGridActive (N : ℕ) (δ : ℝ) : Finset (EuclideanSpace ℝ (Fin 2)) := by
  classical
  exact if δ = 0 then
    (expDistGrid N).filter (· ∈ closure (expDistDomain 2))
  else
    (expDistGrid N).filter (· ∈ marginActiveSet (expDistDomain 2) (expDistPhi 2) δ)

/-- Literal card-normalized `D_C` formula
`(1 / |X ∩ Ω_δ|) * max_{x ∈ X ∩ Ω_δ} |v_2(x) - u(x)|` printed on line 1519 of Section 5.3. -/
def gridMetricCLiteral (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) : ℝ :=
  let S := expDistGridActive N δ
  if h : S.Nonempty then
    (1 / (S.card : ℝ)) * S.sup' h fun x ↦ |expDistEnv 2 x - u x|
  else 0

/-- Discrete `C`-error metric `D_C(u, δ) = max_{x ∈ X ∩ Ω_δ} |v_2(x) - u(x)|` (Section 5.3,
line 1519, repaired without the spurious `1 / |X ∩ Ω_δ|` prefactor). -/
def gridMetricC (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) : ℝ :=
  if h : (expDistGridActive N δ).Nonempty then
    (expDistGridActive N δ).sup' h fun x ↦ |expDistEnv 2 x - u x|
  else 0

/-- Discrete `W^1`-error metric
`D_{W1}(u, δ) = (1 / |X ∩ Ω_δ|) ∑_{x ∈ X ∩ Ω_δ} ‖∇ v_2(x) - ∇ u(x)‖` (Section 5.3, line 1520). -/
def gridMetricW1 (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) : ℝ :=
  let S := expDistGridActive N δ
  if S.card = 0 then 0 else
    (1 / (S.card : ℝ)) * ∑ x ∈ S, ‖∇ (expDistEnv 2) x - ∇ u x‖

/-- Discrete `W^∞`-error metric `D_{W∞}(u, δ) = max_{x ∈ X ∩ Ω_δ} ‖∇ v_2(x) - ∇ u(x)‖`
(Section 5.3, line 1521). -/
def gridMetricWInf (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) : ℝ :=
  if h : (expDistGridActive N δ).Nonempty then
    (expDistGridActive N δ).sup' h fun x ↦ ‖∇ (expDistEnv 2) x - ∇ u x‖
  else 0

/-- Discrete `H^1`-residual metric
`D_{H1}(u, δ) = (1 / |X ∩ Ω_δ|) ∑_{x ∈ X ∩ Ω_δ} |H(∇ u(x), u(x))|` (Section 5.3, line 1524). -/
def gridMetricH1 (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) : ℝ :=
  let S := expDistGridActive N δ
  if S.card = 0 then 0 else
    (1 / (S.card : ℝ)) * ∑ x ∈ S, |expDistH (∇ u x) (u x)|

/-- Discrete `H^∞`-residual metric `D_{H∞}(u, δ) = max_{x ∈ X ∩ Ω_δ} |H(∇ u(x), u(x))|`
(Section 5.3, line 1525). -/
def gridMetricHInf (N : ℕ) (u : EuclideanSpace ℝ (Fin 2) → ℝ) (δ : ℝ) : ℝ :=
  if h : (expDistGridActive N δ).Nonempty then
    (expDistGridActive N δ).sup' h fun x ↦ |expDistH (∇ u x) (u x)|
  else 0

/-- **Discrepancy note for line 1519 (`subsec:numexp`)**: for the constant offset `u = v_2 + 1` with
true uniform error `1`, the literal formula `gridMetricCLiteral N u 0` equals `1 / (N + 1)^2` and
tends to `0` as `N → ∞`, whereas `gridMetricC N u 0 = 1` for every `N ≥ 1`. -/
theorem gridMetricCLiteral_offset_tendsto_zero :
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ expDistEnv 2 x + 1
    (∀ N ≥ 1, gridMetricC N u 0 = 1) ∧
    Tendsto (fun N ↦ gridMetricCLiteral N u 0) atTop (𝓝 0) := by
  intro u
  let gridPt (N : ℕ) (ij : Fin (N + 1) × Fin (N + 1)) : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![(-1 : ℝ) + 2 * (ij.1.1 : ℝ) / (N : ℝ),
      (-1 : ℝ) + 2 * (ij.2.1 : ℝ) / (N : ℝ)]
  have hmem_cl : ∀ (N : ℕ) (ij : Fin (N + 1) × Fin (N + 1)), 1 ≤ N →
      gridPt N ij ∈ closure (expDistDomain 2) := by
    intro N ij hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (by omega)
    rw [Metric.mem_closure_iff]
    intro r hr
    set θ : ℝ := min (1 / 2) (r / 4)
    have hθ_pos : 0 < θ := lt_min (by norm_num) (by positivity)
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let y : EuclideanSpace ℝ (Fin 2) := (1 - θ) • gridPt N ij
    have hcoord : ∀ k : Fin 2, (gridPt N ij).ofLp k ∈ Icc (-1 : ℝ) 1 := fun k ↦ by
      have hk : ∀ a : Fin (N + 1), (-1 : ℝ) + 2 * (a.1 : ℝ) / (N : ℝ) ∈ Icc (-1 : ℝ) 1 :=
        fun a ↦ by
          have ha : (a.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.lt_succ_iff.1 a.2
          have h0 : 0 ≤ 2 * (a.1 : ℝ) / (N : ℝ) := by positivity
          have h2 : 2 * (a.1 : ℝ) / (N : ℝ) ≤ 2 := (div_le_iff₀ hN_pos).2 (by linarith)
          exact ⟨by linarith, by linarith⟩
      fin_cases k
      · simpa [gridPt] using hk ij.1
      · simpa [gridPt] using hk ij.2
    refine ⟨y, ?_, ?_⟩
    · intro k
      simp only [y, PiLp.smul_apply, smul_eq_mul]
      exact ⟨by nlinarith [(hcoord k).1, (hcoord k).2], by nlinarith [(hcoord k).1, (hcoord k).2]⟩
    · have hnorm_grid : ‖gridPt N ij‖ ≤ 2 := by
        have hsq : ‖gridPt N ij‖ ^ 2 ≤ 4 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          have h0 := hcoord 0; have h1 := hcoord 1
          simp only [Real.norm_eq_abs, sq_abs]
          nlinarith [h0.1, h0.2, h1.1, h1.2]
        exact abs_le_of_sq_le_sq' (by linarith) (by norm_num : (0 : ℝ) ≤ 2) |>.2
      have hdiff : gridPt N ij - y = θ • gridPt N ij := by
        dsimp only [y]; rw [sub_smul, one_smul, sub_sub_cancel]
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have hθ_r : θ ≤ r / 4 := min_le_right _ _
      calc θ * ‖gridPt N ij‖ ≤ (r / 4) * 2 :=
            mul_le_mul hθ_r hnorm_grid (norm_nonneg _) (by positivity)
        _ < r := by linarith
  have hact_eq : ∀ N ≥ 1, expDistGridActive N 0 = expDistGrid N := by
    intro N hN
    classical
    simp only [expDistGridActive, ↓reduceIte, Finset.filter_eq_self]
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨ij, _, rfl⟩
    exact hmem_cl N ij hN
  have hne : ∀ N ≥ 1, (expDistGridActive N 0).Nonempty := by
    intro N hN
    rw [hact_eq N hN, expDistGrid]
    exact Finset.Nonempty.image ⟨((0 : Fin (N + 1)), (0 : Fin (N + 1))), Finset.mem_univ _⟩ _
  have hsup_one : ∀ (N : ℕ) (hN : 1 ≤ N),
      (expDistGridActive N 0).sup' (hne N hN) (fun x ↦ |expDistEnv 2 x - u x|) = 1 := by
    intro N hN
    have hdiff : ∀ x : EuclideanSpace ℝ (Fin 2), |expDistEnv 2 x - u x| = 1 := fun x ↦ by
      dsimp [u]; norm_num
    simp_rw [hdiff]
    exact le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (f := fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) (hne N hN).choose_spec)
  refine ⟨fun N hN ↦ ?_, ?_⟩
  · rw [gridMetricC, dite_eq_left (hne N hN), hsup_one N hN]
  · have hcard : ∀ N ≥ 1, (expDistGridActive N 0).card = (N + 1) * (N + 1) := fun N hN ↦ by
      rw [hact_eq N hN, expDistGrid, Finset.card_image_of_injective]
      · simp
      · intro ij₁ ij₂ heq
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
        have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) heq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        have hi : (ij₁.1.1 : ℝ) = (ij₂.1.1 : ℝ) := by field_simp [hN_ne] at h0; linarith
        have hj : (ij₁.2.1 : ℝ) = (ij₂.2.1 : ℝ) := by field_simp [hN_ne] at h1; linarith
        exact Prod.ext (Fin.ext (by exact_mod_cast hi)) (Fin.ext (by exact_mod_cast hj))
    have hlim : Tendsto (fun N : ℕ ↦ 1 / (((N + 1) * (N + 1) : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop <| tendsto_natCast_atTop_atTop.comp <|
        tendsto_atTop_atTop.2 fun b ↦ ⟨b, fun n hn ↦ by nlinarith⟩
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    unfold gridMetricCLiteral; dsimp only
    rw [dite_eq_left (hne N hN), hsup_one N hN, hcard N hN, mul_one]

end GridMetrics

end Papers.arxiv_2602_07770
