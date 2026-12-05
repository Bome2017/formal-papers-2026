module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jannis Halbey, Daniel Deza, Max Zimmer,
Christophe Roux, Bartolomeo Stellato, and Sebastian Pokutta, "Lower Bounds for Frank-Wolfe on
Strongly Convex Sets", arXiv:2602.04378 (v1), https://arxiv.org/abs/2602.04378. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See Papers/arxiv_2602_04378/README.md.
-/

public import Papers.arxiv_2602_04378.PhaseSpace

import Mathlib.Tactic.Positivity

/-!
# Phase-Space Backward Reconstruction Dynamics for Frank-Wolfe on Euclidean Balls

We formalize the backward planar `(r, s)` residual--contraction reconstruction system underlying
the lower-bound construction for Frank-Wolfe with exact line search on Euclidean balls:

- **Backward reconstruction dynamics (`backwardDomain`, `backwardX`, `backwardY`, `backwardMap`)**:
  the restricted domain `M̃ = {(r, s) | 0 < r ≤ 1 / 3 ∧ 0 ≤ s ≤ 1 / (1 + r)}`, sharp lower and
  upper bounds `5 / 12 ≤ 1 / (1 + r) - r ≤ X(r, s) + Y(r, s) ≤ 1 - r`, range inclusion
  `G(M̃) ⊆ M`, exact right-inversion `F(G(r, s)) = (r, s)` on `M̃`, and the polynomial monotonicity
  criterion `s_{t-1} ≤ s_t ↔ (1 - s_t)(2 s_t + 1) ≤ (1 + s_t) r_t (2 s_t + r_t)`.

## Main declarations

- **Backward domain and map**: `Papers.arxiv_2602_04378.backwardDomain`,
  `Papers.arxiv_2602_04378.backwardDomain_def`,
  `Papers.arxiv_2602_04378.mem_backwardDomain_iff`,
  `Papers.arxiv_2602_04378.backwardDomain_subset_forwardDomain`,
  `Papers.arxiv_2602_04378.backwardX`, `Papers.arxiv_2602_04378.backwardX_def`,
  `Papers.arxiv_2602_04378.backwardY`, `Papers.arxiv_2602_04378.backwardY_def`,
  `Papers.arxiv_2602_04378.backwardMap`, `Papers.arxiv_2602_04378.backwardMap_def`,
  `Papers.arxiv_2602_04378.backwardMap_fst`, `Papers.arxiv_2602_04378.backwardMap_snd`.
- **Bounds, range inclusion, and right-inversion**:
  `Papers.arxiv_2602_04378.backwardY_radicand_nonneg`,
  `Papers.arxiv_2602_04378.one_div_one_add_sub_le_backwardX_add_backwardY`,
  `Papers.arxiv_2602_04378.backwardX_add_backwardY_le_one_sub`,
  `Papers.arxiv_2602_04378.five_twelfths_le_backwardX_add_backwardY`,
  `Papers.arxiv_2602_04378.backwardMap_mem_forwardDomain`,
  `Papers.arxiv_2602_04378.five_twelfths_le_backwardMap_snd`,
  `Papers.arxiv_2602_04378.backwardMap_mem_backwardDomain_of_fst_le`,
  `Papers.arxiv_2602_04378.forwardMap_backwardMap`.
- **Monotonicity criterion**: `Papers.arxiv_2602_04378.backwardX_lt_snd`,
  `Papers.arxiv_2602_04378.sub_backwardX_sq_sub_radicand`,
  `Papers.arxiv_2602_04378.backwardMap_snd_le_iff`,
  `Papers.arxiv_2602_04378.backwardMap_snd_lt_iff`.

## Source correspondence

Anchored to `main.tex` (Section 3) and
`appendix.tex` (Appendix B):
- `\label{def: backward dynamics}`, `\label{eq:def Y}`:
  `backwardDomain`, `backwardX`, `backwardY`, `backwardMap`, `mem_backwardDomain_iff`,
  `backwardDomain_subset_forwardDomain`.
- `\label{lem: X Y}`: `backwardY_radicand_nonneg`,
  `one_div_one_add_sub_le_backwardX_add_backwardY`, `backwardX_add_backwardY_le_one_sub`,
  `five_twelfths_le_backwardX_add_backwardY`.
- `\label{lem: backward step}`: `backwardMap_mem_forwardDomain`,
  `five_twelfths_le_backwardMap_snd`, `backwardMap_mem_backwardDomain_of_fst_le`,
  `forwardMap_backwardMap`.
- `\label{lem: monotone condition}`, `\label{eq: monotonicity condition}`:
  `backwardX_lt_snd`, `sub_backwardX_sq_sub_radicand`,
  `backwardMap_snd_le_iff`, `backwardMap_snd_lt_iff`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_04378

section BackwardDynamics

/-! ### Backward reconstruction domain `M̃`, auxiliary functions `X`, `Y`, and map `G` -/

/-- Restricted phase-space domain `M̃ = {(r, s) | 0 < r ≤ 1 / 3 ∧ 0 ≤ s ≤ 1 / (1 + r)}` on which
the backward reconstruction dynamics are defined. -/
def backwardDomain : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 ≤ 1 / 3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / (1 + p.1)}

/-- Definitional unfolding of `backwardDomain`. -/
theorem backwardDomain_def :
    backwardDomain = {p | 0 < p.1 ∧ p.1 ≤ 1 / 3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / (1 + p.1)} := by
  unfold backwardDomain
  rfl

@[simp, grind =]
theorem mem_backwardDomain_iff {p : ℝ × ℝ} :
    p ∈ backwardDomain ↔ 0 < p.1 ∧ p.1 ≤ 1 / 3 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 / (1 + p.1) :=
  Iff.rfl

/-- Inclusion `M̃ ⊆ M` of the backward domain into the forward domain. -/
theorem backwardDomain_subset_forwardDomain : backwardDomain ⊆ forwardDomain := by
  intro p hp
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, hr3, hs0, hs1⟩
  rw [mem_forwardDomain_iff]
  exact Or.inl ⟨hr0, by linarith, hs0, hs1⟩

/-- Polynomial part `X(r, s) = (1 + r) s² - r` of the backward contraction update. -/
def backwardX (r s : ℝ) : ℝ := (1 + r) * s ^ 2 - r

/-- Definitional unfolding of `backwardX`. -/
theorem backwardX_def (r s : ℝ) : backwardX r s = (1 + r) * s ^ 2 - r := by
  unfold backwardX
  rfl

/-- Radical part `Y(r, s) = √((1 - s²)(1 - (1 + r)² s²))` of the backward contraction update. -/
noncomputable def backwardY (r s : ℝ) : ℝ :=
  Real.sqrt ((1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2))

/-- Definitional unfolding of `backwardY`. -/
theorem backwardY_def (r s : ℝ) :
    backwardY r s = Real.sqrt ((1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2)) := by
  unfold backwardY
  rfl

/-- Backward phase-space reconstruction map
`G(r, s) = (r / (X(r, s) + Y(r, s)), X(r, s) + Y(r, s))` selecting the stable preimage branch of
`forwardMap`. -/
noncomputable def backwardMap (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (backwardX p.1 p.2 + backwardY p.1 p.2), backwardX p.1 p.2 + backwardY p.1 p.2)

/-- Definitional unfolding of `backwardMap`. -/
theorem backwardMap_def (p : ℝ × ℝ) :
    backwardMap p =
      (p.1 / (backwardX p.1 p.2 + backwardY p.1 p.2), backwardX p.1 p.2 + backwardY p.1 p.2) := by
  unfold backwardMap
  rfl

@[simp, grind =]
theorem backwardMap_fst (p : ℝ × ℝ) :
    (backwardMap p).1 = p.1 / (backwardX p.1 p.2 + backwardY p.1 p.2) := by
  unfold backwardMap
  rfl

@[simp, grind =]
theorem backwardMap_snd (p : ℝ × ℝ) :
    (backwardMap p).2 = backwardX p.1 p.2 + backwardY p.1 p.2 := by
  unfold backwardMap
  rfl

/-! ### Bounds on `X + Y` and well-definedness of `G` -/

/-- On `backwardDomain`, the radicand `(1 - s²)(1 - (1 + r)² s²)` of `backwardY` is
non-negative. -/
theorem backwardY_radicand_nonneg {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    0 ≤ (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2) := by
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, _, hs0, hs1⟩
  have hr1 : 0 < 1 + p.1 := by linarith
  have hmul : (1 + p.1) * p.2 ≤ 1 := by
    have h' : p.2 * (1 + p.1) ≤ 1 := (le_div_iff₀ hr1).mp hs1
    linarith
  have hfac2 : 0 ≤ 1 - (1 + p.1) ^ 2 * p.2 ^ 2 := by
    have hsq : ((1 + p.1) * p.2) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    linarith
  have hs_le_one : p.2 ≤ 1 := by
    have hlt : 1 / (1 + p.1) < 1 := (div_lt_one hr1).mpr (by linarith)
    exact (hs1.trans_lt hlt).le
  have hfac1 : 0 ≤ 1 - p.2 ^ 2 := by
    have hsq : p.2 ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hs0 hs_le_one 2
    linarith
  exact mul_nonneg hfac1 hfac2

/-- Sharp `s`-endpoint lower bound `1 / (1 + r) - r ≤ X(r, s) + Y(r, s)` valid for all
`(r, s) ∈ backwardDomain`. -/
theorem one_div_one_add_sub_le_backwardX_add_backwardY {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    1 / (1 + p.1) - p.1 ≤ backwardX p.1 p.2 + backwardY p.1 p.2 := by
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, _, hs0, hs1⟩
  have hr1 : 0 < 1 + p.1 := by linarith
  have hmul : (1 + p.1) * p.2 ≤ 1 := by
    have h' : p.2 * (1 + p.1) ≤ 1 := (le_div_iff₀ hr1).mp hs1
    linarith
  have hfac2 : 0 ≤ 1 - (1 + p.1) ^ 2 * p.2 ^ 2 := by
    have hsq : ((1 + p.1) * p.2) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) hmul 2
    linarith
  suffices h_le : (1 - (1 + p.1) ^ 2 * p.2 ^ 2) / (1 + p.1) ≤ backwardY p.1 p.2 by
    rw [backwardX_def]
    have h_diff :
        1 / (1 + p.1) - p.1 - ((1 + p.1) * p.2 ^ 2 - p.1) =
          (1 - (1 + p.1) ^ 2 * p.2 ^ 2) / (1 + p.1) := by
      field_simp [hr1.ne']
      ring
    linarith
  rw [backwardY_def, Real.le_sqrt (by positivity) (backwardY_radicand_nonneg hp)]
  rw [div_pow, div_le_iff₀ (by positivity)]
  have h_ident :
      (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2) * (1 + p.1) ^ 2 -
          (1 - (1 + p.1) ^ 2 * p.2 ^ 2) ^ 2 =
        (1 - (1 + p.1) ^ 2 * p.2 ^ 2) * p.1 * (p.1 + 2) := by ring
  have h_rhs : 0 ≤ (1 - (1 + p.1) ^ 2 * p.2 ^ 2) * p.1 * (p.1 + 2) := by positivity
  linarith

/-- Sharp `s = 0` upper bound `X(r, s) + Y(r, s) ≤ 1 - r` valid for all
`(r, s) ∈ backwardDomain`. -/
theorem backwardX_add_backwardY_le_one_sub {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    backwardX p.1 p.2 + backwardY p.1 p.2 ≤ 1 - p.1 := by
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, _, hs0, hs1⟩
  have hr1 : 0 < 1 + p.1 := by linarith
  have hs_le_one : p.2 ≤ 1 := by
    have hlt : 1 / (1 + p.1) < 1 := (div_lt_one hr1).mpr (by linarith)
    exact (hs1.trans_lt hlt).le
  have hmul : (1 + p.1) * p.2 ≤ 1 := by
    have h' : p.2 * (1 + p.1) ≤ 1 := (le_div_iff₀ hr1).mp hs1
    linarith
  have h_rhs_nonneg : 0 ≤ 1 - (1 + p.1) * p.2 ^ 2 := by
    have hprod : (1 + p.1) * p.2 ^ 2 ≤ 1 * 1 := by
      calc
        (1 + p.1) * p.2 ^ 2 = ((1 + p.1) * p.2) * p.2 := by ring
        _ ≤ 1 * 1 := mul_le_mul hmul hs_le_one hs0 zero_le_one
    linarith
  suffices h_le : backwardY p.1 p.2 ≤ 1 - (1 + p.1) * p.2 ^ 2 by
    rw [backwardX_def]
    linarith
  rw [backwardY_def, Real.sqrt_le_iff]
  refine ⟨h_rhs_nonneg, ?_⟩
  have h_ident :
      (1 - (1 + p.1) * p.2 ^ 2) ^ 2 - (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2) =
        p.1 ^ 2 * p.2 ^ 2 := by ring
  nlinarith [sq_nonneg (p.1 * p.2)]

/-- Uniform positive lower bound `5 / 12 ≤ X(r, s) + Y(r, s)` on `backwardDomain`. -/
theorem five_twelfths_le_backwardX_add_backwardY {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    (5 : ℝ) / 12 ≤ backwardX p.1 p.2 + backwardY p.1 p.2 := by
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, hr3, _, _⟩
  refine (le_trans ?_ (one_div_one_add_sub_le_backwardX_add_backwardY hp))
  have hr1 : 0 < 1 + p.1 := by linarith
  have h_div : (3 : ℝ) / 4 ≤ 1 / (1 + p.1) := by
    rw [div_le_div_iff₀ (by norm_num) hr1]
    linarith
  linarith

/-- For every `(r, s) ∈ backwardDomain`, the backward step `G(r, s)` lands in `forwardDomain`. -/
theorem backwardMap_mem_forwardDomain {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    backwardMap p ∈ forwardDomain := by
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, hr3, _, _⟩
  have hs'_low : (5 : ℝ) / 12 ≤ backwardX p.1 p.2 + backwardY p.1 p.2 :=
    five_twelfths_le_backwardX_add_backwardY hp
  have hs'_pos : 0 < backwardX p.1 p.2 + backwardY p.1 p.2 := by linarith
  have hs'_up : backwardX p.1 p.2 + backwardY p.1 p.2 ≤ 1 - p.1 :=
    backwardX_add_backwardY_le_one_sub hp
  rw [mem_forwardDomain_iff]
  left
  rw [backwardMap_fst, backwardMap_snd]
  have hr'_pos : 0 < p.1 / (backwardX p.1 p.2 + backwardY p.1 p.2) := div_pos hr0 hs'_pos
  refine ⟨hr'_pos, ?_, hs'_pos.le, ?_⟩
  · rw [div_le_one hs'_pos]
    linarith
  · have h1_pos : 0 < 1 + p.1 / (backwardX p.1 p.2 + backwardY p.1 p.2) := by linarith
    rw [le_div_iff₀ h1_pos]
    have h_prod :
        (backwardX p.1 p.2 + backwardY p.1 p.2) *
            (1 + p.1 / (backwardX p.1 p.2 + backwardY p.1 p.2)) =
          backwardX p.1 p.2 + backwardY p.1 p.2 + p.1 := by
      field_simp [hs'_pos.ne']
    linarith

/-- On `backwardDomain`, the reconstructed contraction factor `(G(r, s))₂` is at least
`5 / 12`. -/
theorem five_twelfths_le_backwardMap_snd {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    (5 : ℝ) / 12 ≤ (backwardMap p).2 := by
  rw [backwardMap_snd]
  exact five_twelfths_le_backwardX_add_backwardY hp

/-- If `(r, s) ∈ backwardDomain` and the reconstructed residual `(G(r, s))₁` remains at most
`1 / 3`, then `G(r, s)` stays in `backwardDomain`. -/
theorem backwardMap_mem_backwardDomain_of_fst_le {p : ℝ × ℝ} (hp : p ∈ backwardDomain)
    (hfst : (backwardMap p).1 ≤ 1 / 3) : backwardMap p ∈ backwardDomain := by
  have hmem : backwardMap p ∈ forwardDomain := backwardMap_mem_forwardDomain hp
  rw [mem_backwardDomain_iff]
  exact ⟨fst_pos_of_mem_forwardDomain hmem, hfst,
    snd_nonneg_of_mem_forwardDomain hmem, snd_le_inv_add_one_of_mem_forwardDomain hmem⟩

/-- Right-inverse identity `F(G(r, s)) = (r, s)` for all `(r, s) ∈ backwardDomain`. -/
theorem forwardMap_backwardMap {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    forwardMap (backwardMap p) = p := by
  have hs'_low : (5 : ℝ) / 12 ≤ backwardX p.1 p.2 + backwardY p.1 p.2 :=
    five_twelfths_le_backwardX_add_backwardY hp
  have hs'_pos : 0 < backwardX p.1 p.2 + backwardY p.1 p.2 := by linarith
  have hs0 : 0 ≤ p.2 := (mem_backwardDomain_iff.mp hp).2.2.1
  have hG_mem : backwardMap p ∈ forwardDomain := backwardMap_mem_forwardDomain hp
  have hden_pos :
      0 < 2 - 2 * (backwardMap p).2 - (2 + (backwardMap p).1) * (backwardMap p).1 *
        (backwardMap p).2 ^ 2 :=
    forwardMap_denom_pos hG_mem
  set s' := backwardX p.1 p.2 + backwardY p.1 p.2
  set r' := p.1 / s'
  have hrs : r' * s' = p.1 := div_mul_cancel₀ p.1 hs'_pos.ne'
  have hden_pos' : 0 < 2 - 2 * s' - (2 + r') * r' * s' ^ 2 := by
    simpa only [backwardMap_fst, backwardMap_snd] using hden_pos
  ext
  · rw [forwardMap_fst, backwardMap_fst, backwardMap_snd]
    exact hrs
  · rw [forwardMap_snd, backwardMap_fst, backwardMap_snd]
    rw [Real.sqrt_eq_iff_eq_sq _ hs0]
    · rw [div_eq_iff hden_pos'.ne']
      have hY_sq :
          backwardY p.1 p.2 ^ 2 = (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2) := by
        rw [backwardY_def]
        exact Real.sq_sqrt (backwardY_radicand_nonneg hp)
      have h_sub_sq : (s' - backwardX p.1 p.2) ^ 2 = backwardY p.1 p.2 ^ 2 := by
        have h_diff : s' - backwardX p.1 p.2 = backwardY p.1 p.2 := by
          dsimp [s']
          ring
        rw [h_diff]
      have h_poly :
          1 - (r' + 1) ^ 2 * s' ^ 2 - p.2 ^ 2 * (2 - 2 * s' - (2 + r') * r' * s' ^ 2) =
            -((s' - backwardX p.1 p.2) ^ 2 - (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2)) := by
        rw [backwardX_def]
        calc
          1 - (r' + 1) ^ 2 * s' ^ 2 - p.2 ^ 2 * (2 - 2 * s' - (2 + r') * r' * s' ^ 2)
            = 1 - (r' * s' + s') ^ 2 -
                p.2 ^ 2 * (2 - 2 * s' - 2 * (r' * s') * s' - (r' * s') ^ 2) := by ring
          _ = 1 - (p.1 + s') ^ 2 -
                p.2 ^ 2 * (2 - 2 * s' - 2 * p.1 * s' - p.1 ^ 2) := by rw [hrs]
          _ = -((s' - ((1 + p.1) * p.2 ^ 2 - p.1)) ^ 2 -
                (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2)) := by ring
      linarith
    · exact div_nonneg (forwardMap_num_nonneg hG_mem) hden_pos.le

/-! ### Backward monotonicity criterion -/

/-- On `backwardDomain`, the polynomial part `backwardX r s` is strictly less than `s`. -/
theorem backwardX_lt_snd {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    backwardX p.1 p.2 < p.2 := by
  rcases mem_backwardDomain_iff.mp hp with ⟨hr0, _, hs0, hs1⟩
  have hr1 : 0 < 1 + p.1 := by linarith
  have hmul : (1 + p.1) * p.2 ≤ 1 := by
    have h' : p.2 * (1 + p.1) ≤ 1 := (le_div_iff₀ hr1).mp hs1
    linarith
  rw [backwardX_def]
  have h_ident : p.2 - ((1 + p.1) * p.2 ^ 2 - p.1) = p.1 + p.2 * (1 - (1 + p.1) * p.2) := by ring
  have h_nonneg : 0 ≤ p.2 * (1 - (1 + p.1) * p.2) := mul_nonneg hs0 (by linarith)
  linarith

/-- Exact algebraic factorization of `(s - X(r, s))² - Y(r, s)²` factoring out `1 - s`. -/
theorem sub_backwardX_sq_sub_radicand (r s : ℝ) :
    (s - backwardX r s) ^ 2 - (1 - s ^ 2) * (1 - (1 + r) ^ 2 * s ^ 2) =
      (1 - s) * ((1 + s) * r * (2 * s + r) - (1 - s) * (2 * s + 1)) := by
  rw [backwardX_def]
  ring

/-- Monotonicity criterion for the backward dynamics (`s_{t-1} ≤ s_t`): for
`(r, s) ∈ backwardDomain`, `(G(r, s))₂ ≤ s` holds if and only if
`(1 - s)(2 s + 1) ≤ (1 + s) r (2 s + r)`. -/
theorem backwardMap_snd_le_iff {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    (backwardMap p).2 ≤ p.2 ↔
      (1 - p.2) * (2 * p.2 + 1) ≤ (1 + p.2) * p.1 * (2 * p.2 + p.1) := by
  have hs_lt_one : p.2 < 1 :=
    snd_lt_one_of_mem_forwardDomain (backwardDomain_subset_forwardDomain hp)
  have h1_sub_pos : 0 < 1 - p.2 := by linarith
  have h_diff_pos : 0 < p.2 - backwardX p.1 p.2 := sub_pos.mpr (backwardX_lt_snd hp)
  have hrad_nonneg : 0 ≤ (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2) :=
    backwardY_radicand_nonneg hp
  rw [backwardMap_snd]
  have h_le_iff :
      backwardX p.1 p.2 + backwardY p.1 p.2 ≤ p.2 ↔
        backwardY p.1 p.2 ≤ p.2 - backwardX p.1 p.2 := by
    constructor <;> intro h <;> linarith
  rw [h_le_iff, backwardY_def, Real.sqrt_le_iff]
  have h_fact := sub_backwardX_sq_sub_radicand p.1 p.2
  constructor
  · rintro ⟨_, hsq⟩
    have hprod_nonneg :
        0 ≤ (1 - p.2) * ((1 + p.2) * p.1 * (2 * p.2 + p.1) - (1 - p.2) * (2 * p.2 + 1)) := by
      linarith
    have hinner : 0 ≤ (1 + p.2) * p.1 * (2 * p.2 + p.1) - (1 - p.2) * (2 * p.2 + 1) :=
      nonneg_of_mul_nonneg_right hprod_nonneg h1_sub_pos
    linarith
  · intro hpoly
    refine ⟨h_diff_pos.le, ?_⟩
    have hprod_nonneg :
        0 ≤ (1 - p.2) * ((1 + p.2) * p.1 * (2 * p.2 + p.1) - (1 - p.2) * (2 * p.2 + 1)) :=
      mul_nonneg h1_sub_pos.le (by linarith)
    linarith

/-- Strict monotonicity criterion for the backward dynamics (`s_{t-1} < s_t`): for
`(r, s) ∈ backwardDomain`, `(G(r, s))₂ < s` holds if and only if
`(1 - s)(2 s + 1) < (1 + s) r (2 s + r)`. -/
theorem backwardMap_snd_lt_iff {p : ℝ × ℝ} (hp : p ∈ backwardDomain) :
    (backwardMap p).2 < p.2 ↔
      (1 - p.2) * (2 * p.2 + 1) < (1 + p.2) * p.1 * (2 * p.2 + p.1) := by
  have hs_lt_one : p.2 < 1 :=
    snd_lt_one_of_mem_forwardDomain (backwardDomain_subset_forwardDomain hp)
  have h1_sub_pos : 0 < 1 - p.2 := by linarith
  have h_diff_pos : 0 < p.2 - backwardX p.1 p.2 := sub_pos.mpr (backwardX_lt_snd hp)
  have hrad_nonneg : 0 ≤ (1 - p.2 ^ 2) * (1 - (1 + p.1) ^ 2 * p.2 ^ 2) :=
    backwardY_radicand_nonneg hp
  rw [backwardMap_snd]
  have h_lt_iff :
      backwardX p.1 p.2 + backwardY p.1 p.2 < p.2 ↔
        backwardY p.1 p.2 < p.2 - backwardX p.1 p.2 := by
    constructor <;> intro h <;> linarith
  rw [h_lt_iff, backwardY_def, Real.sqrt_lt' h_diff_pos]
  have h_fact := sub_backwardX_sq_sub_radicand p.1 p.2
  constructor
  · intro hsq
    have hprod_pos :
        0 < (1 - p.2) * ((1 + p.2) * p.1 * (2 * p.2 + p.1) - (1 - p.2) * (2 * p.2 + 1)) := by
      linarith
    have hinner : 0 < (1 + p.2) * p.1 * (2 * p.2 + p.1) - (1 - p.2) * (2 * p.2 + 1) :=
      pos_of_mul_pos_right hprod_pos h1_sub_pos.le
    linarith
  · intro hpoly
    have hprod_pos :
        0 < (1 - p.2) * ((1 + p.2) * p.1 * (2 * p.2 + p.1) - (1 - p.2) * (2 * p.2 + 1)) :=
      mul_pos h1_sub_pos (by linarith)
    linarith

end BackwardDynamics

end Papers.arxiv_2602_04378
