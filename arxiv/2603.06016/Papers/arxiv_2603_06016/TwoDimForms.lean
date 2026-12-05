module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg N. German, "On the spectrum of
   Diophantine exponents of lattices", arXiv:2603.06016, https://arxiv.org/abs/2603.06016.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06016.HyperbolicMinima

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Two-Dimensional Case and Additional Linear Forms

Formalizes the first half of Section 3 of Oleg N. German's *On the spectrum of Diophantine
exponents of lattices* (`arXiv:2603.06016v1`): the modified geometric mean
$\Pi_\mathbf{L}(\mathbf{x})$, the modified irrationality measure $\psi_{\Gamma,\mathbf{L}}(t)$,
the exponents $\omega_\mathbf{L}(\Gamma)$ and $\bar\omega_\mathbf{L}(\Gamma)$, Minkowski's bound
(3), logarithmic bad approximability, sector bounds on $\mathcal{S}_0$, and Lemma 1
(`formsDiophantineExponent_eq_max`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_06016.formsGeomMean`, `formsIrrationalityMeasure`,
  `formsIrrationalityMeasureWRT`: modified geometric mean $\Pi_\mathbf{L}(\mathbf{x})$ and
  irrationality measure $\psi_{\Gamma,\mathbf{L}}(t)$.
* `Papers.arxiv_2603_06016.formsDiophantineExponent`, `formsWeakUniformExponent`: exponents
  $\omega_\mathbf{L}(\Gamma)$ and $\bar\omega_\mathbf{L}(\Gamma)$ in `EReal`.
* `Papers.arxiv_2603_06016.neg_div_le_formsWeakUniformExponent`,
  `formsWeakUniformExponent_le_formsDiophantineExponent`: Minkowski bound (3).
* `Papers.arxiv_2603_06016.HasNonzeroCoeffs`, `PairwiseNonProportional`,
  `IsLogBadlyApproximable`: regularity and logarithmic bad approximability conditions on forms.
* `Papers.arxiv_2603_06016.formsDiophantineExponent_eq_max`: Lemma 1, computing
  $\omega_\mathbf{L}(\Gamma) = \max(0, (2\delta - n)/(n + 2))$.

## Source correspondence

* Section 3, Equation (3), and Lemma 1,
  lines 330--414 of Oleg N. German, *On the spectrum of Diophantine exponents of lattices*,
  `arXiv:2603.06016v1`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Pointwise Topology ENNReal

namespace Papers.arxiv_2603_06016

/-! ### Modified functionals and exponents for additional linear forms -/

/-- The modified geometric mean $\Pi_\mathbf{L}(\mathbf{x}) = \big|x_1 x_2 \prod_{i=1}^n
\ell_i(\mathbf{x})\big|^{1/(n+2)}$ for $\mathbf{x} \in \mathbb{R}^2$ and an $n$-tuple
$\mathbf{L}$ of linear forms on $\mathbb{R}^2$. -/
noncomputable def formsGeomMean {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (x : Fin 2 → ℝ) : ℝ :=
  (|x 0 * x 1 * ∏ i : Fin n, L i x|) ^ ((1 : ℝ) / ((n : ℝ) + 2))

theorem formsGeomMean_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (x : Fin 2 → ℝ) :
    formsGeomMean L x = (|x 0 * x 1 * ∏ i : Fin n, L i x|) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := rfl

@[simp, grind =]
theorem formsGeomMean_neg {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (x : Fin 2 → ℝ) :
    formsGeomMean L (-x) = formsGeomMean L x := by
  simp only [formsGeomMean, Pi.neg_apply, neg_mul, mul_neg, neg_neg, map_neg, Finset.prod_neg,
    Finset.card_univ, Fintype.card_fin]
  have habs : |x 0 * x 1 * ((-1 : ℝ) ^ n * ∏ i : Fin n, L i x)| =
      |x 0 * x 1 * ∏ i : Fin n, L i x| := by
    rw [mul_left_comm (x 0 * x 1), abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  rw [habs]

@[simp]
theorem formsGeomMean_nonneg {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (x : Fin 2 → ℝ) :
    0 ≤ formsGeomMean L x :=
  Real.rpow_nonneg (abs_nonneg _) _

@[simp, grind =]
theorem formsGeomMean_zero {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) :
    formsGeomMean L 0 = 0 := by
  rw [formsGeomMean]
  have hexp : ((1 : ℝ) / ((n : ℝ) + 2)) ≠ 0 := by positivity
  simp only [Pi.zero_apply, mul_zero, zero_mul, abs_zero]
  exact Real.zero_rpow hexp

@[simp, grind =]
theorem formsGeomMean_smul {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (c : ℝ) (x : Fin 2 → ℝ) :
    formsGeomMean L (c • x) = |c| * formsGeomMean L x := by
  have hn : (n : ℝ) + 2 ≠ 0 := by positivity
  simp only [formsGeomMean, Pi.smul_apply, smul_eq_mul, map_smul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hre : (c * x 0) * (c * x 1) * (c ^ n * ∏ i : Fin n, L i x) =
      c ^ (n + 2) * (x 0 * x 1 * ∏ i : Fin n, L i x) := by ring
  rw [hre, abs_mul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg c) _) (abs_nonneg _),
    ← Real.rpow_natCast |c| (n + 2), ← Real.rpow_mul (abs_nonneg c)]
  push_cast
  rw [mul_one_div_cancel hn, Real.rpow_one]

/-- The modified irrationality measure $\psi_{\Gamma,\mathbf{L}}(t)$ for a lattice $\Gamma \subseteq
\mathbb{R}^2$ and an $n$-tuple of linear forms $\mathbf{L}$ with respect to the sup-norm. -/
noncomputable def formsIrrationalityMeasure {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  sInf (formsGeomMean L '' {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t})

theorem formsIrrationalityMeasure_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) :
    formsIrrationalityMeasure L Γ t =
      sInf (formsGeomMean L '' {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}) := rfl

/-- The modified irrationality measure $\psi_{\Gamma,\mathbf{L},N}(t)$ with respect to an
arbitrary seminorm $N$ on $\mathbb{R}^2$. -/
noncomputable def formsIrrationalityMeasureWRT {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) : ℝ :=
  sInf (formsGeomMean L '' {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < N x ∧ N x ≤ t})

theorem formsIrrationalityMeasureWRT_def {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) :
    formsIrrationalityMeasureWRT N L Γ t =
      sInf (formsGeomMean L '' {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < N x ∧ N x ≤ t}) := rfl

@[simp, grind =]
theorem formsIrrationalityMeasureWRT_normSeminorm {n : ℕ}
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) :
    formsIrrationalityMeasureWRT (normSeminorm ℝ (Fin 2 → ℝ)) L Γ t =
      formsIrrationalityMeasure L Γ t := rfl

theorem bddBelow_image_formsGeomMean {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (S : Set (Fin 2 → ℝ)) : BddBelow (formsGeomMean L '' S) :=
  ⟨0, by rintro _ ⟨x, -, rfl⟩; exact formsGeomMean_nonneg L x⟩

theorem formsIrrationalityMeasureWRT_nonneg {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) :
    0 ≤ formsIrrationalityMeasureWRT N L Γ t := by
  rw [formsIrrationalityMeasureWRT]
  rcases (formsGeomMean L '' {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < N x ∧ N x ≤ t}).eq_empty_or_nonempty
    with h | h
  · simp [h]
  · refine le_csInf h ?_; rintro _ ⟨x, -, rfl⟩; exact formsGeomMean_nonneg L x

@[simp]
theorem formsIrrationalityMeasure_nonneg {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (t : ℝ) : 0 ≤ formsIrrationalityMeasure L Γ t :=
  formsIrrationalityMeasureWRT_nonneg (normSeminorm ℝ (Fin 2 → ℝ)) L Γ t

theorem formsIrrationalityMeasureWRT_le_of_mem {n : ℕ} {N : Seminorm ℝ (Fin 2 → ℝ)}
    {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)} {Γ : Submodule ℤ (Fin 2 → ℝ)} {t : ℝ} {x : Fin 2 → ℝ}
    (hxΓ : x ∈ Γ) (hxpos : 0 < N x) (hxle : N x ≤ t) :
    formsIrrationalityMeasureWRT N L Γ t ≤ formsGeomMean L x :=
  csInf_le (bddBelow_image_formsGeomMean L _) ⟨x, ⟨hxΓ, hxpos, hxle⟩, rfl⟩

theorem formsIrrationalityMeasure_le_of_mem {n : ℕ} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} {t : ℝ} {x : Fin 2 → ℝ}
    (hxΓ : x ∈ Γ) (hxpos : 0 < ‖x‖) (hxle : ‖x‖ ≤ t) :
    formsIrrationalityMeasure L Γ t ≤ formsGeomMean L x :=
  formsIrrationalityMeasureWRT_le_of_mem (N := normSeminorm ℝ (Fin 2 → ℝ)) hxΓ hxpos hxle

/-- The modified regular Diophantine exponent $\omega_\mathbf{L}(\Gamma)$ of $\Gamma \subseteq
\mathbb{R}^2$ with respect to additional linear forms $\mathbf{L}$. -/
noncomputable def formsDiophantineExponent {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
      Filter.atTop < ⊤})

theorem formsDiophantineExponent_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    formsDiophantineExponent L Γ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
          Filter.atTop < ⊤}) := rfl

/-- The modified weak uniform Diophantine exponent $\bar\omega_\mathbf{L}(\Gamma)$ of
$\Gamma \subseteq \mathbb{R}^2$ with respect to additional linear forms $\mathbf{L}$. -/
noncomputable def formsWeakUniformExponent {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) : EReal :=
  sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
      Filter.atTop < ⊤})

theorem formsWeakUniformExponent_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    formsWeakUniformExponent L Γ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
          Filter.atTop < ⊤}) := rfl

private theorem liminf_ofReal_atTop_lt_top_iff' (g : ℝ → ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (g t)) Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, g t ≤ C := by
  rw [Filter.liminf_eq]
  constructor
  · intro hlt
    set L := sSup {a : ℝ≥0∞ | ∀ᶠ t in Filter.atTop, a ≤ ENNReal.ofReal (g t)}
    have hL : L ≠ ⊤ := hlt.ne
    let C : ℝ := L.toReal + 1
    have hCpos : 0 < C := by positivity
    refine ⟨C, hCpos, fun T ↦ ?_⟩
    have hnot : ¬ (∀ᶠ t in Filter.atTop, ENNReal.ofReal C ≤ ENNReal.ofReal (g t)) := fun hev ↦ by
      have hle : ENNReal.ofReal C ≤ L := le_sSup hev
      have hLt : L < ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_toReal hL]
        exact (ENNReal.ofReal_lt_ofReal_iff hCpos).mpr (by linarith)
      exact not_lt_of_ge hle hLt
    rw [Filter.eventually_atTop] at hnot
    push Not at hnot
    obtain ⟨t, htT, hlt_t⟩ := hnot T
    refine ⟨t, htT, ?_⟩
    by_contra! hgt
    exact not_le_of_gt hlt_t (ENNReal.ofReal_le_ofReal hgt.le)
  · rintro ⟨C, hCpos, hfreq⟩
    refine lt_of_le_of_lt (sSup_le fun a ha ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    change ∀ᶠ n : ℝ in Filter.atTop, a ≤ ENNReal.ofReal (g n) at ha
    rw [Filter.eventually_atTop] at ha
    obtain ⟨T, hT⟩ := ha
    obtain ⟨t, htT, hgt⟩ := hfreq T
    exact (hT t htT).trans (ENNReal.ofReal_le_ofReal hgt)

theorem limsup_ofReal_atTop_lt_top_iff' (g : ℝ → ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (g t)) Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, ∀ t ≥ T, g t ≤ C := by
  rw [Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨a, ⟨ha, ha_top⟩⟩
    change ∀ᶠ n : ℝ in Filter.atTop, ENNReal.ofReal (g n) ≤ a at ha
    rw [Filter.eventually_atTop] at ha
    obtain ⟨T, hT⟩ := ha
    let C : ℝ := a.toReal + 1
    have hCpos : 0 < C := by positivity
    have haC : a ≤ ENNReal.ofReal C := by
      rw [← ENNReal.ofReal_toReal ha_top.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact ⟨C, hCpos, T, fun t ht ↦ (ENNReal.ofReal_le_ofReal_iff hCpos.le).mp ((hT t ht).trans haC)⟩
  · rintro ⟨C, hCpos, T, hT⟩
    refine ⟨ENNReal.ofReal C, ?_, ENNReal.ofReal_lt_top⟩
    change ∀ᶠ n : ℝ in Filter.atTop, ENNReal.ofReal (g n) ≤ ENNReal.ofReal C
    rw [Filter.eventually_atTop]
    exact ⟨T, fun t ht ↦ ENNReal.ofReal_le_ofReal (hT t ht)⟩

theorem liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff {n : ℕ}
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (γ : ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, t ^ γ * formsIrrationalityMeasure L Γ t ≤ C :=
  liminf_ofReal_atTop_lt_top_iff' _

theorem limsup_rpow_mul_formsIrrationalityMeasure_lt_top_iff {n : ℕ}
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (γ : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, ∀ t ≥ T, t ^ γ * formsIrrationalityMeasure L Γ t ≤ C :=
  limsup_ofReal_atTop_lt_top_iff' _

/-- For every tuple of linear forms $\mathbf{L}$ and lattice $\Gamma$,
$\bar\omega_\mathbf{L}(\Gamma) \le \omega_\mathbf{L}(\Gamma)$. -/
theorem formsWeakUniformExponent_le_formsDiophantineExponent {n : ℕ}
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    formsWeakUniformExponent L Γ ≤ formsDiophantineExponent L Γ := by
  refine sSup_le_sSup (Set.image_mono fun γ hγ ↦ ?_)
  change Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasure L Γ t))
    Filter.atTop < ⊤
  exact lt_of_le_of_lt (Filter.liminf_le_limsup isBounded_le_of_top isBounded_ge_of_bot) hγ

/-- Minkowski's convex body bound (3) for additional linear forms: for every full-rank lattice
$\Gamma \subseteq \mathbb{R}^2$ and every $n$-tuple of linear forms $\mathbf{L}$,
$\bar\omega_\mathbf{L}(\Gamma) \ge -\frac{n}{n+2}$. -/
theorem neg_div_le_formsWeakUniformExponent {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    ((-((n : ℝ) / ((n : ℝ) + 2)) : ℝ) : EReal) ≤ formsWeakUniformExponent L Γ := by
  refine le_sSup ⟨-((n : ℝ) / ((n : ℝ) + 2)), ?_, rfl⟩
  change Filter.limsup (fun t : ℝ ↦
    ENNReal.ofReal (t ^ (-((n : ℝ) / ((n : ℝ) + 2))) * formsIrrationalityMeasure L Γ t))
    Filter.atTop < ⊤
  rw [limsup_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
  let K : ℝ := ∏ i : Fin n, (|L i (Pi.single 0 1)| + |L i (Pi.single 1 1)|)
  have hK_nonneg : 0 ≤ K := Finset.prod_nonneg fun i _ ↦ by positivity
  have hbound : ∀ x : Fin 2 → ℝ, |∏ i : Fin n, L i x| ≤ K * ‖x‖ ^ n := fun x ↦ by
    have hform : ∀ i : Fin n, |L i x| ≤ (|L i (Pi.single 0 1)| + |L i (Pi.single 1 1)|) * ‖x‖ := by
      intro i
      have hx : x = x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) := by
        ext j; fin_cases j <;> simp
      calc |L i x| = |x 0 * L i (Pi.single 0 1) + x 1 * L i (Pi.single 1 1)| := by
            conv_lhs => rw [hx]
            simp [map_add, map_smul, smul_eq_mul]
        _ ≤ |x 0 * L i (Pi.single 0 1)| + |x 1 * L i (Pi.single 1 1)| := abs_add_le _ _
        _ = |x 0| * |L i (Pi.single 0 1)| + |x 1| * |L i (Pi.single 1 1)| := by
            rw [abs_mul, abs_mul]
        _ ≤ ‖x‖ * |L i (Pi.single 0 1)| + ‖x‖ * |L i (Pi.single 1 1)| := by
            gcongr
            · exact norm_le_pi_norm x 0
            · exact norm_le_pi_norm x 1
        _ = (|L i (Pi.single 0 1)| + |L i (Pi.single 1 1)|) * ‖x‖ := by ring
    calc |∏ i : Fin n, L i x| = ∏ i : Fin n, |L i x| := Finset.abs_prod Finset.univ _
      _ ≤ ∏ i : Fin n, ((|L i (Pi.single 0 1)| + |L i (Pi.single 1 1)|) * ‖x‖) :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ hform i
      _ = K * ‖x‖ ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  let ccov : ℝ := (ZLattice.covolume Γ) ^ ((1 : ℝ) / 2)
  have hcov_pos : 0 < ccov := Real.rpow_pos_of_pos (ZLattice.covolume_pos Γ volume) _
  obtain ⟨t₀, _, hshell, -, -⟩ := exists_pos_threshold_irrationalityMeasure (by decide : 1 ≤ 2) Γ
  let T : ℝ := max (max ccov t₀) 1
  let C : ℝ := (ccov ^ 2 * K) ^ ((1 : ℝ) / ((n : ℝ) + 2)) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, T, fun t ht ↦ ?_⟩
  have ht_cov : ccov ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht_t₀ : t₀ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht_one : 1 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
  have hcov_bd : irrationalityMeasure Γ t ≤ ccov :=
    irrationalityMeasure_le_covolume_rpow (by decide : 1 ≤ 2) Γ ht_cov
  obtain ⟨x, hxΓ, hxpos, hxle, hxeq⟩ := (hshell t ht_t₀).2
  have hx_norm_pos : 0 < ‖x‖ := hxpos
  have hprod_le : |x 0 * x 1| ≤ ccov ^ 2 := by
    have hmean_sq : (coordGeomMean x) ^ 2 = |x 0 * x 1| := by
      rw [coordGeomMean_def, Fin.prod_univ_two, ← abs_mul]
      have hn : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [hn, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
        one_div_mul_cancel two_ne_zero, Real.rpow_one]
    calc |x 0 * x 1| = (coordGeomMean x) ^ 2 := hmean_sq.symm
      _ = (irrationalityMeasure Γ t) ^ 2 := by rw [hxeq]
      _ ≤ ccov ^ 2 := by gcongr; exact irrationalityMeasure_nonneg Γ t
  have hforms_le : formsGeomMean L x ≤ (ccov ^ 2 * K * t ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
    rw [formsGeomMean_def, abs_mul]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc |x 0 * x 1| * |∏ i : Fin n, L i x| ≤ ccov ^ 2 * (K * ‖x‖ ^ n) :=
          mul_le_mul hprod_le (hbound x) (abs_nonneg _) (by positivity)
      _ ≤ ccov ^ 2 * (K * t ^ n) := by gcongr
      _ = ccov ^ 2 * K * t ^ n := by ring
  have hpsi_le : formsIrrationalityMeasure L Γ t ≤
      (ccov ^ 2 * K) ^ ((1 : ℝ) / ((n : ℝ) + 2)) * t ^ ((n : ℝ) / ((n : ℝ) + 2)) := by
    refine (formsIrrationalityMeasure_le_of_mem hxΓ hx_norm_pos hxle).trans ?_
    refine hforms_le.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (pow_nonneg ht_pos.le n),
      ← Real.rpow_natCast t n, ← Real.rpow_mul ht_pos.le, mul_one_div]
  have hmul : t ^ (-((n : ℝ) / ((n : ℝ) + 2))) * formsIrrationalityMeasure L Γ t ≤
      (ccov ^ 2 * K) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
    calc t ^ (-((n : ℝ) / ((n : ℝ) + 2))) * formsIrrationalityMeasure L Γ t
        ≤ t ^ (-((n : ℝ) / ((n : ℝ) + 2))) *
            ((ccov ^ 2 * K) ^ ((1 : ℝ) / ((n : ℝ) + 2)) * t ^ ((n : ℝ) / ((n : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hpsi_le (Real.rpow_nonneg ht_pos.le _)
      _ = (ccov ^ 2 * K) ^ ((1 : ℝ) / ((n : ℝ) + 2)) *
            (t ^ (-((n : ℝ) / ((n : ℝ) + 2))) * t ^ ((n : ℝ) / ((n : ℝ) + 2))) := by ring
      _ = (ccov ^ 2 * K) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
          rw [← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, mul_one]
  linarith

/-! ### Nonzero coefficients, pairwise non-proportionality, and logarithmic bad approximability -/

/-- Each linear form in $\mathbf{L}$ has nonzero coefficients in both coordinate variables. -/
def HasNonzeroCoeffs {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) : Prop :=
  ∀ (i : Fin n) (j : Fin 2), L i (Pi.single j 1) ≠ 0

theorem hasNonzeroCoeffs_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) :
    HasNonzeroCoeffs L ↔ ∀ (i : Fin n) (j : Fin 2), L i (Pi.single j 1) ≠ 0 := Iff.rfl

/-- No two distinct linear forms in $\mathbf{L}$ are proportional. -/
def PairwiseNonProportional {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) : Prop :=
  Pairwise fun i j ↦ ∀ c : ℝ, L i ≠ c • L j

theorem pairwiseNonProportional_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) :
    PairwiseNonProportional L ↔ Pairwise fun i j ↦ ∀ c : ℝ, L i ≠ c • L j := Iff.rfl

/-- The $n$-tuple of linear forms $\mathbf{L}$ is logarithmically badly approximable with
respect to $\Gamma$ if there exist $\varepsilon > 0$ and $c > 0$ such that
$|\ell_i(\mathbf{x})| > c / (\|\mathbf{x}\| \log^{1+\varepsilon}(1 + \|\mathbf{x}\|))$ for all
$i$ and all nonzero $\mathbf{x} \in \Gamma$. -/
def IsLogBadlyApproximable {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
    ∀ (i : Fin n), ∀ x ∈ Γ, x ≠ 0 →
      c / (‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε)) < |L i x|

theorem isLogBadlyApproximable_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) :
    IsLogBadlyApproximable L Γ ↔
      ∃ ε : ℝ, 0 < ε ∧ ∃ c : ℝ, 0 < c ∧
        ∀ (i : Fin n), ∀ x ∈ Γ, x ≠ 0 →
          c / (‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε)) < |L i x| := Iff.rfl

/-! ### Sector decomposition and bounds on $\Pi_{\mathbf{L}}(\mathbf{x})$ -/

private theorem linearForm_apply_two (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 2 → ℝ) :
    f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) := by
  have hx : x = x 0 • Pi.single 0 (1 : ℝ) + x 1 • Pi.single 1 (1 : ℝ) := by
    ext j; fin_cases j <;> simp
  conv_lhs => rw [hx]
  simp [map_add, map_smul, smul_eq_mul]

private theorem linearForm_abs_le (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (x : Fin 2 → ℝ) :
    |f x| ≤ (|f (Pi.single 0 1)| + |f (Pi.single 1 1)|) * ‖x‖ := by
  rw [linearForm_apply_two]
  calc |x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1)|
      ≤ |x 0 * f (Pi.single 0 1)| + |x 1 * f (Pi.single 1 1)| := abs_add_le _ _
    _ = |x 0| * |f (Pi.single 0 1)| + |x 1| * |f (Pi.single 1 1)| := by rw [abs_mul, abs_mul]
    _ ≤ ‖x‖ * |f (Pi.single 0 1)| + ‖x‖ * |f (Pi.single 1 1)| := by
        gcongr
        · exact norm_le_pi_norm x 0
        · exact norm_le_pi_norm x 1
    _ = (|f (Pi.single 0 1)| + |f (Pi.single 1 1)|) * ‖x‖ := by ring

private theorem norm_fin_two_eq_max (x : Fin 2 → ℝ) : ‖x‖ = max |x 0| |x 1| := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1)

private theorem exists_linearForm_lower_bound_of_coord_lt_one (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (hf0 : f (Pi.single 0 1) ≠ 0) (hf1 : f (Pi.single 1 1) ≠ 0) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → min |x 0| |x 1| < 1 → a * ‖x‖ ≤ |f x| := by
  let α := |f (Pi.single 0 1)|
  let β := |f (Pi.single 1 1)|
  have hα : 0 < α := abs_pos.mpr hf0
  have hβ : 0 < β := abs_pos.mpr hf1
  let a : ℝ := min α β / 2
  have ha : 0 < a := by positivity
  let R : ℝ := max (3 * (α + β) / min α β) 2
  have hR : 0 < R := by positivity
  refine ⟨a, R, ha, hR, fun x hxR hmin ↦ ?_⟩
  have hnorm_eq := norm_fin_two_eq_max x
  have hlarge : 3 * (α + β) / min α β ≤ ‖x‖ := (le_max_left _ _).trans hxR
  rcases le_or_gt |x 0| |x 1| with h01 | h10
  · have hmax_eq : ‖x‖ = |x 1| := by rw [hnorm_eq, max_eq_right h01]
    have hx0 : |x 0| < 1 := min_eq_left h01 ▸ hmin
    have hR1 : 2 * α / β < ‖x‖ := by
      have h1 : 2 * α / β < 3 * (α + β) / min α β := by
        have : min α β ≤ β := min_le_right α β
        have : 2 * α * min α β < 3 * (α + β) * β := by nlinarith [min_le_right α β]
        exact div_lt_div_iff₀ hβ (by positivity) |>.mpr this
      exact h1.trans_le hlarge
    have hsub : α * |x 0| ≤ (β / 2) * |x 1| := by
      have h1 : α < (β / 2) * ‖x‖ := by
        have hpos_div : 2 * α / β = α / (β / 2) := by ring
        rw [hpos_div, div_lt_iff₀' (by positivity)] at hR1
        exact hR1
      calc α * |x 0| ≤ α * 1 := mul_le_mul_of_nonneg_left hx0.le hα.le
        _ = α := mul_one α
        _ ≤ (β / 2) * ‖x‖ := h1.le
        _ = (β / 2) * |x 1| := by rw [hmax_eq]
    have htri : |f (Pi.single 1 1) * x 1| - |f (Pi.single 0 1) * x 0| ≤ |f x| := by
      have h := abs_sub_abs_le_abs_add (x 1 * f (Pi.single 1 1)) (x 0 * f (Pi.single 0 1))
      have hadd : |x 1 * f (Pi.single 1 1) + x 0 * f (Pi.single 0 1)| = |f x| := by
        conv_rhs => rw [linearForm_apply_two f x]
        rw [add_comm]
      have hm1 : |f (Pi.single 1 1) * x 1| = |x 1 * f (Pi.single 1 1)| := by rw [mul_comm]
      have hm0 : |f (Pi.single 0 1) * x 0| = |x 0 * f (Pi.single 0 1)| := by rw [mul_comm]
      linarith
    calc a * ‖x‖ ≤ (β / 2) * |x 1| := by
          rw [hmax_eq]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (min_le_right α β) zero_le_two) (abs_nonneg _)
      _ = β * |x 1| - (β / 2) * |x 1| := by ring
      _ ≤ β * |x 1| - α * |x 0| := by linarith
      _ = |f (Pi.single 1 1) * x 1| - |f (Pi.single 0 1) * x 0| := by simp [α, β, abs_mul]
      _ ≤ |f x| := htri
  · have hmax_eq : ‖x‖ = |x 0| := by rw [hnorm_eq, max_eq_left h10.le]
    have hx1 : |x 1| < 1 := min_eq_right h10.le ▸ hmin
    have hR0 : 2 * β / α < ‖x‖ := by
      have h1 : 2 * β / α < 3 * (α + β) / min α β := by
        have : 2 * β * min α β < 3 * (α + β) * α := by nlinarith [min_le_left α β]
        exact div_lt_div_iff₀ hα (by positivity) |>.mpr this
      exact h1.trans_le hlarge
    have hsub : β * |x 1| ≤ (α / 2) * |x 0| := by
      have h1 : β < (α / 2) * ‖x‖ := by
        have hpos_div : 2 * β / α = β / (α / 2) := by ring
        rw [hpos_div, div_lt_iff₀' (by positivity)] at hR0
        exact hR0
      calc β * |x 1| ≤ β * 1 := mul_le_mul_of_nonneg_left hx1.le hβ.le
        _ = β := mul_one β
        _ ≤ (α / 2) * ‖x‖ := h1.le
        _ = (α / 2) * |x 0| := by rw [hmax_eq]
    have htri : |f (Pi.single 0 1) * x 0| - |f (Pi.single 1 1) * x 1| ≤ |f x| := by
      have h := abs_sub_abs_le_abs_add (x 0 * f (Pi.single 0 1)) (x 1 * f (Pi.single 1 1))
      have hadd : |x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1)| = |f x| := by
        conv_rhs => rw [linearForm_apply_two f x]
      have hm0 : |f (Pi.single 0 1) * x 0| = |x 0 * f (Pi.single 0 1)| := by rw [mul_comm]
      have hm1 : |f (Pi.single 1 1) * x 1| = |x 1 * f (Pi.single 1 1)| := by rw [mul_comm]
      linarith
    calc a * ‖x‖ ≤ (α / 2) * |x 0| := by
          rw [hmax_eq]
          exact mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (min_le_left α β) zero_le_two) (abs_nonneg _)
      _ = α * |x 0| - (α / 2) * |x 0| := by ring
      _ ≤ α * |x 0| - β * |x 1| := by linarith
      _ = |f (Pi.single 0 1) * x 0| - |f (Pi.single 1 1) * x 1| := by simp [α, β, abs_mul]
      _ ≤ |f x| := htri

private theorem exists_linearForm_lower_bound_of_other_lt_one
    (f g : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (hfg : ∀ c : ℝ, f ≠ c • g) (hgf : ∀ c : ℝ, g ≠ c • f) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → |g x| < 1 → a * ‖x‖ ≤ |f x| := by
  let a₁ := f (Pi.single 0 1)
  let a₂ := f (Pi.single 1 1)
  let b₁ := g (Pi.single 0 1)
  let b₂ := g (Pi.single 1 1)
  have hdet : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    intro hzero
    by_cases hb1 : b₁ = 0
    · by_cases hb2 : b₂ = 0
      · apply hgf 0
        ext j; fin_cases j <;> simp [b₁, b₂, hb1, hb2]
      · have ha1 : a₁ = 0 := by
          have : a₁ * b₂ = 0 := by rw [hb1, mul_zero, sub_zero] at hzero; exact hzero
          exact (mul_eq_zero.mp this).resolve_right hb2
        apply hfg (a₂ / b₂)
        ext j; fin_cases j
        · simp [a₁, b₁, ha1, hb1]
        · change a₂ = (a₂ / b₂) * b₂; exact (div_mul_cancel₀ a₂ hb2).symm
    · apply hfg (a₁ / b₁)
      ext j; fin_cases j
      · change a₁ = (a₁ / b₁) * b₁; exact (div_mul_cancel₀ a₁ hb1).symm
      · change a₂ = (a₁ / b₁) * b₂
        field_simp [hb1]
        linarith
  have hg_ne : |b₁| + |b₂| ≠ 0 := by
    intro h0
    have hb1 : b₁ = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg b₂]) (abs_nonneg b₁))
    have hb2 : b₂ = 0 := abs_eq_zero.mp (le_antisymm (by linarith [abs_nonneg b₁]) (abs_nonneg b₂))
    apply hdet; simp [hb1, hb2]
  have hdet_pos : 0 < |a₁ * b₂ - a₂ * b₁| := abs_pos.mpr hdet
  have hg_pos : 0 < |b₁| + |b₂| := lt_of_le_of_ne (by positivity) hg_ne.symm
  let M_f := |a₁| + |a₂|
  let M_g := |b₁| + |b₂|
  let a : ℝ := |a₁ * b₂ - a₂ * b₁| / (2 * M_g)
  let R : ℝ := max (2 * M_f / |a₁ * b₂ - a₂ * b₁|) 1
  refine ⟨a, R, by positivity, by positivity, fun x hxR hgx ↦ ?_⟩
  have hgx_id : g x = x 0 * b₁ + x 1 * b₂ := linearForm_apply_two g x
  have hfx_id : f x = x 0 * a₁ + x 1 * a₂ := linearForm_apply_two f x
  have hcomb0 : b₂ * f x - a₂ * g x = (a₁ * b₂ - a₂ * b₁) * x 0 := by rw [hfx_id, hgx_id]; ring
  have hcomb1 : a₁ * g x - b₁ * f x = (a₁ * b₂ - a₂ * b₁) * x 1 := by rw [hfx_id, hgx_id]; ring
  have hbound_x : |a₁ * b₂ - a₂ * b₁| * ‖x‖ ≤ M_g * |f x| + M_f * |g x| := by
    rw [norm_fin_two_eq_max, mul_max_of_nonneg _ _ hdet_pos.le]
    refine max_le ?_ ?_
    · calc |a₁ * b₂ - a₂ * b₁| * |x 0| = |(a₁ * b₂ - a₂ * b₁) * x 0| := (abs_mul _ _).symm
        _ = |b₂ * f x - a₂ * g x| := by rw [← hcomb0]
        _ ≤ |b₂ * f x| + |a₂ * g x| := abs_sub _ _
        _ = |b₂| * |f x| + |a₂| * |g x| := by rw [abs_mul, abs_mul]
        _ ≤ (|b₁| + |b₂|) * |f x| + (|a₁| + |a₂|) * |g x| := by
            gcongr <;> linarith [abs_nonneg b₁, abs_nonneg a₁]
    · calc |a₁ * b₂ - a₂ * b₁| * |x 1| = |(a₁ * b₂ - a₂ * b₁) * x 1| := (abs_mul _ _).symm
        _ = |a₁ * g x - b₁ * f x| := by rw [← hcomb1]
        _ ≤ |a₁ * g x| + |b₁ * f x| := abs_sub _ _
        _ = |a₁| * |g x| + |b₁| * |f x| := by rw [abs_mul, abs_mul]
        _ ≤ M_g * |f x| + M_f * |g x| := by
            rw [add_comm]
            gcongr <;> linarith [abs_nonneg b₂, abs_nonneg a₂]
  have hMf_lt : M_f * |g x| ≤ (|a₁ * b₂ - a₂ * b₁| / 2) * ‖x‖ := by
    have hR1 : 2 * M_f / |a₁ * b₂ - a₂ * b₁| ≤ ‖x‖ := (le_max_left _ _).trans hxR
    have h1 : M_f ≤ (|a₁ * b₂ - a₂ * b₁| / 2) * ‖x‖ := by
      have hdiv : 2 * M_f / |a₁ * b₂ - a₂ * b₁| = M_f / (|a₁ * b₂ - a₂ * b₁| / 2) := by ring
      rw [hdiv, div_le_iff₀' (by positivity)] at hR1
      exact hR1
    calc M_f * |g x| ≤ M_f * 1 := mul_le_mul_of_nonneg_left hgx.le (by positivity)
      _ = M_f := mul_one M_f
      _ ≤ (|a₁ * b₂ - a₂ * b₁| / 2) * ‖x‖ := h1
  have hMg_ge : (|a₁ * b₂ - a₂ * b₁| / 2) * ‖x‖ ≤ M_g * |f x| := by linarith
  calc a * ‖x‖ = ((|a₁ * b₂ - a₂ * b₁| / 2) * ‖x‖) / M_g := by
        dsimp [a, M_g]; field_simp [hg_pos.ne']
    _ ≤ (M_g * |f x|) / M_g := div_le_div_of_nonneg_right hMg_ge hg_pos.le
    _ = |f x| := mul_div_cancel_left₀ |f x| hg_pos.ne'

theorem exists_forms_bounds_on_coord_lt_one {n : ℕ}
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (hcoeffs : HasNonzeroCoeffs L) :
    ∃ c₁ c₂ R : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < R ∧
      ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → min |x 0| |x 1| < 1 →
        c₁ * ‖x‖ ^ n ≤ |∏ i : Fin n, L i x| ∧ |∏ i : Fin n, L i x| ≤ c₂ * ‖x‖ ^ n := by
  classical
  have hi : ∀ i : Fin n, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → min |x 0| |x 1| < 1 → a * ‖x‖ ≤ |L i x| :=
    fun i ↦ exists_linearForm_lower_bound_of_coord_lt_one (L i) (hcoeffs i 0) (hcoeffs i 1)
  choose a_i R_i ha_pos hR_pos h_lb using hi
  let c₁ : ℝ := ∏ i : Fin n, a_i i
  let c₂ : ℝ := ∏ i : Fin n, (|L i (Pi.single 0 1)| + |L i (Pi.single 1 1)|)
  have hc₁ : 0 < c₁ := Finset.prod_pos fun i _ ↦ ha_pos i
  have hc₂ : 0 < c₂ := Finset.prod_pos fun i _ ↦ by
    have : 0 < |L i (Pi.single 0 1)| := abs_pos.mpr (hcoeffs i 0)
    linarith [abs_nonneg (L i (Pi.single 1 1))]
  let R : ℝ := Finset.univ.fold max 1 R_i
  have hR_ge_one : 1 ≤ R := (Finset.le_fold_max (b := (1 : ℝ)) (f := R_i) (s := Finset.univ) 1).mpr
    (Or.inl le_rfl)
  have hR_ge_i : ∀ i : Fin n, R_i i ≤ R := fun i ↦
    (Finset.le_fold_max (b := (1 : ℝ)) (f := R_i) (s := Finset.univ) (R_i i)).mpr
      (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
  refine ⟨c₁, c₂, R, hc₁, hc₂, lt_of_lt_of_le zero_lt_one hR_ge_one, fun x hxR hmin ↦ ⟨?_, ?_⟩⟩
  · have hx_lb : ∀ i : Fin n, a_i i * ‖x‖ ≤ |L i x| :=
      fun i ↦ h_lb i x ((hR_ge_i i).trans hxR) hmin
    have hnorm_nn : 0 ≤ ‖x‖ := norm_nonneg x
    calc c₁ * ‖x‖ ^ n = (∏ i : Fin n, a_i i) * (∏ _i : Fin n, ‖x‖) := by simp [c₁]
      _ = ∏ i : Fin n, (a_i i * ‖x‖) := (Finset.prod_mul_distrib).symm
      _ ≤ ∏ i : Fin n, |L i x| :=
          Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (ha_pos i).le hnorm_nn) fun i _ ↦ hx_lb i
      _ = |∏ i : Fin n, L i x| := (Finset.abs_prod Finset.univ _).symm
  · calc |∏ i : Fin n, L i x| = ∏ i : Fin n, |L i x| := Finset.abs_prod Finset.univ _
      _ ≤ ∏ i : Fin n, ((|L i (Pi.single 0 1)| + |L i (Pi.single 1 1)|) * ‖x‖) :=
          Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) fun i _ ↦ linearForm_abs_le (L i) x
      _ = c₂ * ‖x‖ ^ n := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem exists_formsGeomMean_pos_of_lt_top_and_logBad {n : ℕ}
    (Γ : Submodule ℤ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (hlogbad : IsLogBadlyApproximable L Γ)
    (hω : diophantineExponent Γ ≠ ⊤) :
    ∀ x ∈ Γ, x ≠ 0 → 0 < formsGeomMean L x := by
  intro x hxΓ hx0
  have hcoord_pos : 0 < coordGeomMean x := by
    by_contra! hle
    have h0 : coordGeomMean x = 0 := le_antisymm hle (coordGeomMean_nonneg x)
    exact hω (diophantineExponent_eq_top_of_exists_coordGeomMean_eq_zero Γ ⟨x, hxΓ, hx0, h0⟩)
  rw [coordGeomMean_pos_iff (by decide : 1 ≤ 2)] at hcoord_pos
  obtain ⟨ε, hε, c, hc, hbad⟩ := hlogbad
  have hx_norm : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hlog_pos : 0 < Real.log (1 + ‖x‖) := Real.log_pos (by linarith)
  have hL_ne : ∀ i : Fin n, L i x ≠ 0 := fun i ↦ by
    have hgt := hbad i x hxΓ hx0
    have hdiv_pos : 0 < c / (‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε)) := by positivity
    exact abs_pos.mp (hdiv_pos.trans hgt)
  rw [formsGeomMean_def]
  refine Real.rpow_pos_of_pos (abs_pos.mpr ?_) _
  exact mul_ne_zero (mul_ne_zero (hcoord_pos 0) (hcoord_pos 1))
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hL_ne i)

private theorem exists_coord_mul_lower_bound_of_form_lt_one (f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
    (hf0 : f (Pi.single 0 1) ≠ 0) (hf1 : f (Pi.single 1 1) ≠ 0) :
    ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
      ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → |f x| < 1 → a * ‖x‖ ^ 2 ≤ |x 0 * x 1| := by
  let k0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 0
  let k1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj 1
  obtain ⟨a0, R0, ha0, hR0, hb0⟩ := exists_linearForm_lower_bound_of_other_lt_one k0 f
    (fun c hc ↦ by
      have h1 := LinearMap.congr_fun hc (Pi.single 1 1)
      have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
      have hk01 : k0 (Pi.single 1 1) = 0 := by simp [k0]
      have hk00 : k0 (Pi.single 0 1) = 1 := by simp [k0]
      rw [hk01, LinearMap.smul_apply, smul_eq_mul] at h1
      rw [hk00, LinearMap.smul_apply, smul_eq_mul] at h0
      rcases mul_eq_zero.mp h1.symm with rfl | hzero
      · simp at h0
      · exact hf1 hzero)
    (fun c hc ↦ by
      have h1 := LinearMap.congr_fun hc (Pi.single 1 1)
      simp [k0, hf1] at h1)
  obtain ⟨a1, R1, ha1, hR1, hb1⟩ := exists_linearForm_lower_bound_of_other_lt_one k1 f
    (fun c hc ↦ by
      have h0 := LinearMap.congr_fun hc (Pi.single 0 1)
      have h1 := LinearMap.congr_fun hc (Pi.single 1 1)
      have hk10 : k1 (Pi.single 0 1) = 0 := by simp [k1]
      have hk11 : k1 (Pi.single 1 1) = 1 := by simp [k1]
      rw [hk10, LinearMap.smul_apply, smul_eq_mul] at h0
      rw [hk11, LinearMap.smul_apply, smul_eq_mul] at h1
      rcases mul_eq_zero.mp h0.symm with rfl | hzero
      · simp at h1
      · exact hf0 hzero)
    (fun c hc ↦ by
      have h1 := LinearMap.congr_fun hc (Pi.single 0 1)
      simp [k1, hf0] at h1)
  refine ⟨a0 * a1, max R0 R1, mul_pos ha0 ha1, lt_max_of_lt_left hR0, fun x hxR hfx ↦ ?_⟩
  have h0 : a0 * ‖x‖ ≤ |x 0| := hb0 x ((le_max_left _ _).trans hxR) hfx
  have h1 : a1 * ‖x‖ ≤ |x 1| := hb1 x ((le_max_right _ _).trans hxR) hfx
  rw [abs_mul]
  calc (a0 * a1) * ‖x‖ ^ 2 = (a0 * ‖x‖) * (a1 * ‖x‖) := by ring
    _ ≤ |x 0| * |x 1| := mul_le_mul h0 h1 (by positivity) (abs_nonneg _)

theorem exists_formsGeomMean_ge_one_of_not_coord_lt_one {n : ℕ} (hn : 1 ≤ n)
    (Γ : Submodule ℤ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (hcoeffs : HasNonzeroCoeffs L)
    (hnonprop : PairwiseNonProportional L) (hlogbad : IsLogBadlyApproximable L Γ) :
    ∃ R : ℝ, 0 < R ∧
      ∀ x ∈ Γ, R ≤ ‖x‖ → ¬ min |x 0| |x 1| < 1 → (1 : ℝ) ≤ formsGeomMean L x := by
  classical
  obtain ⟨ε, hε, c, hc, hbad⟩ := hlogbad
  have hj_bound : ∀ j : Fin n, ∃ Rj : ℝ, 0 < Rj ∧
      ∀ x ∈ Γ, Rj ≤ ‖x‖ → |L j x| < 1 → (1 : ℝ) ≤ formsGeomMean L x := by
    intro j
    obtain ⟨ac, Rc, hac, hRc, hcb⟩ :=
      exists_coord_mul_lower_bound_of_form_lt_one (L j) (hcoeffs j 0) (hcoeffs j 1)
    have hother : ∀ i : Fin n, i ≠ j → ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
        ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → |L j x| < 1 → a * ‖x‖ ≤ |L i x| := fun i hij ↦
      exists_linearForm_lower_bound_of_other_lt_one (L i) (L j) (hnonprop hij) (hnonprop hij.symm)
    have hother' : ∀ i : Fin n, ∃ a R : ℝ, 0 < a ∧ 0 < R ∧
        ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → |L j x| < 1 → i ≠ j → a * ‖x‖ ≤ |L i x| := fun i ↦ by
      by_cases hij : i = j
      · exact ⟨1, 1, zero_lt_one, zero_lt_one, fun _ _ _ hne ↦ absurd hij hne⟩
      · obtain ⟨a, R, ha, hR, h⟩ := hother i hij
        exact ⟨a, R, ha, hR, fun x hx hlj _ ↦ h x hx hlj⟩
    choose ai Ri hai_pos hRi_pos hi_lb using hother'
    let P : ℝ := ac * c * ∏ i ∈ Finset.univ.erase j, ai i
    have hP : 0 < P := mul_pos (mul_pos hac hc) (Finset.prod_pos fun i _ ↦ hai_pos i)
    have hlog_littleO : (fun t : ℝ ↦ (Real.log (1 + t)) ^ (1 + ε)) =o[Filter.atTop]
        (fun t : ℝ ↦ t ^ (n : ℝ)) := by
      have h1 : (fun t : ℝ ↦ (Real.log t) ^ (1 + ε)) =o[Filter.atTop] (fun t : ℝ ↦ t ^ (n : ℝ)) :=
        isLittleO_log_rpow_rpow_atTop (1 + ε) (by exact_mod_cast hn)
      have h2 := h1.comp_tendsto
        (Filter.tendsto_atTop_add_const_left Filter.atTop (1 : ℝ) tendsto_id)
      have h3 : (fun t : ℝ ↦ (1 + t) ^ (n : ℝ)) =O[Filter.atTop] (fun t : ℝ ↦ t ^ (n : ℝ)) := by
        rw [Asymptotics.isBigO_iff]
        refine ⟨2 ^ n, (Filter.eventually_ge_atTop 1).mono fun t ht ↦ ?_⟩
        have hle : 1 + t ≤ 2 * t := by linarith
        have hp1 : 0 ≤ (1 + t) ^ (n : ℝ) := Real.rpow_nonneg (by positivity) _
        have hpt : 0 ≤ t ^ (n : ℝ) := Real.rpow_nonneg (by positivity) _
        rw [Real.norm_of_nonneg hp1, Real.norm_of_nonneg hpt]
        calc (1 + t) ^ (n : ℝ) ≤ (2 * t) ^ (n : ℝ) :=
              Real.rpow_le_rpow (by positivity) hle (by positivity)
          _ = 2 ^ (n : ℝ) * t ^ (n : ℝ) := Real.mul_rpow (by positivity) (by positivity)
          _ = (2 : ℝ) ^ n * t ^ (n : ℝ) := by rw [Real.rpow_natCast]
      have h2' : (fun t : ℝ ↦ (Real.log (1 + t)) ^ (1 + ε)) =o[Filter.atTop]
          (fun t : ℝ ↦ (1 + t) ^ (n : ℝ)) := by
        refine h2.congr' (Eventually.of_forall fun t ↦ rfl) (Eventually.of_forall fun t ↦ rfl)
      exact h2'.trans_isBigO h3
    obtain ⟨Rlog, hRlog⟩ := Filter.eventually_atTop.mp (hlog_littleO.bound (by positivity : 0 < P))
    let R_erase : ℝ := Finset.univ.fold max 1 Ri
    have hR_erase : ∀ i : Fin n, Ri i ≤ R_erase := fun i ↦
      (Finset.le_fold_max (b := (1 : ℝ)) (f := Ri) (s := Finset.univ) (Ri i)).mpr
        (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
    let Rj : ℝ := max (max Rc R_erase) (max Rlog 1)
    have hRj_pos : 0 < Rj :=
      lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨Rj, hRj_pos, fun x hxΓ hxRj hLj ↦ ?_⟩
    have hxRc : Rc ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_left _ _).trans hxRj)
    have hxRlog : Rlog ≤ ‖x‖ := (le_max_left _ _).trans ((le_max_right _ _).trans hxRj)
    have hx1 : 1 ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hxRj)
    have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx1)
    have hcoord_lb : ac * ‖x‖ ^ 2 ≤ |x 0 * x 1| := hcb x hxRc hLj
    have hother_lb : (∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1) ≤
        ∏ i ∈ Finset.univ.erase j, |L i x| := by
      have hcard : (Finset.univ.erase j).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      calc (∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1)
          = (∏ i ∈ Finset.univ.erase j, ai i) * (∏ _i ∈ Finset.univ.erase j, ‖x‖) := by
            rw [Finset.prod_const, hcard]
        _ = ∏ i ∈ Finset.univ.erase j, (ai i * ‖x‖) := (Finset.prod_mul_distrib).symm
        _ ≤ ∏ i ∈ Finset.univ.erase j, |L i x| :=
            Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (hai_pos i).le (norm_nonneg x))
              fun i hi ↦ hi_lb i x ((hR_erase i).trans ((le_max_right _ _).trans
                ((le_max_left _ _).trans hxRj))) hLj (Finset.ne_of_mem_erase hi)
    have hLj_lb : c / (‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε)) ≤ |L j x| :=
      (hbad j x hxΓ hx0).le
    have hlog_pos : 0 < Real.log (1 + ‖x‖) := Real.log_pos (by linarith)
    have hlog_bd : (Real.log (1 + ‖x‖)) ^ (1 + ε) ≤ P * ‖x‖ ^ (n : ℝ) := by
      have hb := hRlog ‖x‖ hxRlog
      have h1 : 0 ≤ (Real.log (1 + ‖x‖)) ^ (1 + ε) := Real.rpow_nonneg hlog_pos.le _
      have h2 : 0 ≤ ‖x‖ ^ (n : ℝ) := Real.rpow_nonneg (norm_nonneg x) _
      rwa [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2] at hb
    have hden_pos : 0 < ‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε) := by positivity
    have hprod_ge_one : 1 ≤ |x 0 * x 1 * ∏ i : Fin n, L i x| := by
      rw [abs_mul, Finset.abs_prod, ← Finset.mul_prod_erase Finset.univ (fun i ↦ |L i x|)
        (Finset.mem_univ j)]
      have hpow_split : ‖x‖ ^ 2 * ‖x‖ ^ (n - 1) = ‖x‖ ^ n * ‖x‖ := by
        calc ‖x‖ ^ 2 * ‖x‖ ^ (n - 1) = ‖x‖ ^ (2 + (n - 1)) := (pow_add ‖x‖ 2 (n - 1)).symm
          _ = ‖x‖ ^ (n + 1) := by congr 1; omega
          _ = ‖x‖ ^ n * ‖x‖ := pow_succ ‖x‖ n
      have hcore : P * ‖x‖ ^ n ≤
          (ac * ‖x‖ ^ 2) * (c * ((∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1))) / ‖x‖ := by
        have hpos_norm : ‖x‖ ≠ 0 := by linarith
        have herase_prod : P = ac * c * ∏ i ∈ Finset.univ.erase j, ai i := rfl
        rw [herase_prod]
        have hre : ac * c * (∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ n =
            (ac * ‖x‖ ^ 2) *
              (c * ((∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1))) / ‖x‖ := by
          calc ac * c * (∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ n
              = ac * c * (∏ i ∈ Finset.univ.erase j, ai i) * (‖x‖ ^ n * ‖x‖) / ‖x‖ := by
                field_simp [hpos_norm]
            _ = ac * c * (∏ i ∈ Finset.univ.erase j, ai i) *
                  (‖x‖ ^ 2 * ‖x‖ ^ (n - 1)) / ‖x‖ := by rw [hpow_split]
            _ = (ac * ‖x‖ ^ 2) *
                  (c * ((∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1))) / ‖x‖ := by ring
        exact hre.le
      have h1 : 1 ≤ (P * ‖x‖ ^ (n : ℝ)) / (Real.log (1 + ‖x‖)) ^ (1 + ε) :=
        (one_le_div (Real.rpow_pos_of_pos hlog_pos _)).mpr hlog_bd
      rw [Real.rpow_natCast] at h1
      have hprod_nn : 0 ≤ (∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1) :=
        mul_nonneg (Finset.prod_nonneg fun i _ ↦ (hai_pos i).le) (pow_nonneg (norm_nonneg x) _)
      have hmid_nn : 0 ≤ c / (‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε)) *
          ((∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1)) := by positivity
      calc 1 ≤ (P * ‖x‖ ^ n) / (Real.log (1 + ‖x‖)) ^ (1 + ε) := h1
        _ ≤ ((ac * ‖x‖ ^ 2) * (c * ((∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1))) / ‖x‖) /
              (Real.log (1 + ‖x‖)) ^ (1 + ε) :=
            div_le_div_of_nonneg_right hcore (Real.rpow_nonneg hlog_pos.le _)
        _ = (ac * ‖x‖ ^ 2) * ((c / (‖x‖ * (Real.log (1 + ‖x‖)) ^ (1 + ε))) *
              ((∏ i ∈ Finset.univ.erase j, ai i) * ‖x‖ ^ (n - 1))) := by ring
        _ ≤ |x 0 * x 1| * (|L j x| * ∏ i ∈ Finset.univ.erase j, |L i x|) :=
            mul_le_mul hcoord_lb (mul_le_mul hLj_lb hother_lb hprod_nn (by positivity))
              hmid_nn (abs_nonneg _)
    rw [formsGeomMean_def]
    exact Real.one_le_rpow hprod_ge_one (by positivity)
  choose Rj hRj_pos hj_ge using hj_bound
  let R : ℝ := Finset.univ.fold max 1 Rj
  have hR_ge_one : 1 ≤ R := (Finset.le_fold_max (b := (1 : ℝ)) (f := Rj) (s := Finset.univ) 1).mpr
    (Or.inl le_rfl)
  have hR_ge_j : ∀ j : Fin n, Rj j ≤ R := fun j ↦
    (Finset.le_fold_max (b := (1 : ℝ)) (f := Rj) (s := Finset.univ) (Rj j)).mpr
      (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)
  refine ⟨R, lt_of_lt_of_le zero_lt_one hR_ge_one, fun x hxΓ hxR hnmin ↦ ?_⟩
  by_cases hex : ∃ j : Fin n, |L j x| < 1
  · obtain ⟨j, hLj⟩ := hex
    exact hj_ge j x hxΓ ((hR_ge_j j).trans hxR) hLj
  · push Not at hex
    have h0 : 1 ≤ |x 0| := le_trans (not_lt.mp hnmin) (min_le_left _ _)
    have h1 : 1 ≤ |x 1| := le_trans (not_lt.mp hnmin) (min_le_right _ _)
    have hprod_ge : 1 ≤ |x 0 * x 1 * ∏ i : Fin n, L i x| := by
      rw [abs_mul, abs_mul, Finset.abs_prod]
      have hp1 : 1 ≤ |x 0| * |x 1| := by nlinarith
      have hp2 : 1 ≤ ∏ i : Fin n, |L i x| := by
        calc (1 : ℝ) = ∏ _i : Fin n, (1 : ℝ) := by simp
          _ ≤ ∏ i : Fin n, |L i x| := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ hex i
      nlinarith
    rw [formsGeomMean_def]
    exact Real.one_le_rpow hprod_ge (by positivity)

/-! ### Lemma 1: $\omega_{\mathbf{L}}(\Gamma) = \max\big(0, \frac{2\delta - n}{n+2}\big)$ -/

private theorem ereal_coe_le_of_forall_lt' {γ : ℝ} {M : EReal}
    (h : ∀ δ : ℝ, δ < γ → (δ : EReal) ≤ M) : (γ : EReal) ≤ M := by
  by_contra! hlt
  induction M using EReal.rec with
  | bot => exact not_le_of_gt (EReal.bot_lt_coe (γ - 1)) (h (γ - 1) (by linarith))
  | coe m =>
    have hm : m < γ := EReal.coe_lt_coe_iff.mp hlt
    have hmid := EReal.coe_le_coe_iff.mp (h ((m + γ) / 2) (by linarith))
    linarith
  | top => exact not_top_lt hlt

/-- **Lemma 1**: For $n \ge 1$, if $\mathbf{L}$ has nonzero
coefficients, pairwise non-proportional forms, and is logarithmically badly approximable with
respect to the full-rank lattice $\Gamma \subseteq \mathbb{R}^2$ with $\omega(\Gamma) = \delta$,
then $\omega_\mathbf{L}(\Gamma) = \max\big(0, \frac{2\delta - n}{n + 2}\big)$. -/
theorem formsDiophantineExponent_eq_max {n : ℕ} (hn : 1 ≤ n)
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (hcoeffs : HasNonzeroCoeffs L) (hnonprop : PairwiseNonProportional L)
    (hlogbad : IsLogBadlyApproximable L Γ) {δ : ℝ}
    (hω : diophantineExponent Γ = (δ : EReal)) :
    formsDiophantineExponent L Γ =
      ((max (0 : ℝ) ((2 * δ - (n : ℝ)) / ((n : ℝ) + 2)) : ℝ) : EReal) := by
  have hω_ne_top : diophantineExponent Γ ≠ ⊤ := by simp [hω]
  have hforms_pos : ∀ x ∈ Γ, x ≠ 0 → 0 < formsGeomMean L x :=
    exists_formsGeomMean_pos_of_lt_top_and_logBad Γ L hlogbad hω_ne_top
  obtain ⟨c₁, c₂, R₁, hc₁, hc₂, hR₁, hcoord_bds⟩ :=
    exists_forms_bounds_on_coord_lt_one L hcoeffs
  obtain ⟨R₂, hR₂, hnot_coord⟩ :=
    exists_formsGeomMean_ge_one_of_not_coord_lt_one hn Γ L hcoeffs hnonprop hlogbad
  let R : ℝ := max R₁ R₂
  have hR_pos : 0 < R := lt_max_of_lt_left hR₁
  have hδ_nonneg : 0 ≤ δ := by
    have hz := zero_le_diophantineExponent (by decide : 1 ≤ 2) Γ
    rwa [hω, EReal.coe_nonneg] at hz
  have hcoord_sq : ∀ x : Fin 2 → ℝ, coordGeomMean x ^ 2 = |x 0 * x 1| := fun x ↦ by
    rw [coordGeomMean_def, Fin.prod_univ_two, ← abs_mul]
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      one_div_mul_cancel two_ne_zero, Real.rpow_one]
  have hforms_S0_lb : ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → min |x 0| |x 1| < 1 →
      c₁ ^ ((1 : ℝ) / ((n : ℝ) + 2)) * (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) ≤
        formsGeomMean L x := by
    intro x hxR hmin
    have hlb := (hcoord_bds x ((le_max_left R₁ R₂).trans hxR) hmin).1
    rw [formsGeomMean_def, abs_mul, ← hcoord_sq, ← Real.mul_rpow hc₁.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc c₁ * (coordGeomMean x ^ 2 * ‖x‖ ^ n) = coordGeomMean x ^ 2 * (c₁ * ‖x‖ ^ n) := by ring
      _ ≤ coordGeomMean x ^ 2 * |∏ i : Fin n, L i x| :=
          mul_le_mul_of_nonneg_left hlb (sq_nonneg _)
  have hforms_S0_ub : ∀ x : Fin 2 → ℝ, R ≤ ‖x‖ → min |x 0| |x 1| < 1 →
      formsGeomMean L x ≤
        c₂ ^ ((1 : ℝ) / ((n : ℝ) + 2)) *
          (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
    intro x hxR hmin
    have hub := (hcoord_bds x ((le_max_left R₁ R₂).trans hxR) hmin).2
    rw [formsGeomMean_def, abs_mul, ← hcoord_sq, ← Real.mul_rpow hc₂.le (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    calc coordGeomMean x ^ 2 * |∏ i : Fin n, L i x| ≤ coordGeomMean x ^ 2 * (c₂ * ‖x‖ ^ n) :=
          mul_le_mul_of_nonneg_left hub (sq_nonneg _)
      _ = c₂ * (coordGeomMean x ^ 2 * ‖x‖ ^ n) := by ring
  obtain ⟨v₀, hv₀Γ, hv₀_ne⟩ := exists_ne_zero_mem_of_isZLattice (by decide : 1 ≤ 2) Γ
  -- Part 1: Upper bound `formsDiophantineExponent L Γ ≤ max 0 ((2 * δ - n) / (n + 2))`
  have hub_exp : formsDiophantineExponent L Γ ≤
      ((max (0 : ℝ) ((2 * δ - (n : ℝ)) / ((n : ℝ) + 2)) : ℝ) : EReal) := by
    refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    by_cases hγ0 : γ ≤ 0
    · exact EReal.coe_le_coe_iff.mpr (hγ0.trans (le_max_left _ _))
    · push Not at hγ0
      rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff] at hγ
      obtain ⟨C, hCpos, hfreq⟩ := hγ
      suffices hle : (((((n : ℝ) + 2) * γ + (n : ℝ)) / 2 : ℝ) : EReal) ≤ diophantineExponent Γ by
        rw [hω, EReal.coe_le_coe_iff] at hle
        exact EReal.coe_le_coe_iff.mpr (le_trans (by
          have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [le_div_iff₀ hn2]
          linarith) (le_max_right _ _))
      refine ereal_coe_le_of_forall_lt' fun α hα ↦ ?_
      refine le_sSup ⟨α, ?_, rfl⟩
      change Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ α * irrationalityMeasure Γ t))
        Filter.atTop < ⊤
      rw [liminf_rpow_mul_irrationalityMeasure_lt_top_iff]
      let K₁ : ℝ := c₁ ^ ((1 : ℝ) / ((n : ℝ) + 2))
      have hK₁ : 0 < K₁ := by positivity
      let ε_exp : ℝ := (((n : ℝ) + 2) * γ + (n : ℝ)) / 2 - α
      have hε_exp : 0 < ε_exp := sub_pos.mpr hα
      refine ⟨1, zero_lt_one, fun T ↦ ?_⟩
      let M₁ : ℝ := ((C + 1) / K₁) ^ (((n : ℝ) + 2) / 2)
      have hM₁_pos : 0 < M₁ := by positivity
      obtain ⟨R_ε, hR_ε⟩ := Filter.eventually_atTop.mp
        ((tendsto_rpow_atTop hε_exp).eventually_ge_atTop M₁)
      let T_eff : ℝ := max (max (max R T) (max R_ε 1)) ‖v₀‖
      let BT := {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ T_eff}
      have hBT_fin : BT.Finite := finite_mem_and_norm_pos_and_norm_le Γ T_eff
      obtain ⟨mT, hmT_pos, hmT⟩ : ∃ mT : ℝ, 0 < mT ∧ ∀ x ∈ BT, mT ≤ formsGeomMean L x := by
        rcases BT.eq_empty_or_nonempty with hempty | hne
        · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hempty] at hx⟩
        · obtain ⟨w, hw, hwmin⟩ := Set.exists_min_image BT (formsGeomMean L) hBT_fin hne
          exact ⟨formsGeomMean L w, hforms_pos w hw.1 (norm_pos_iff.mp hw.2.1), hwmin⟩
      let δ₀ : ℝ := min mT 1
      have hδ₀ : 0 < δ₀ := lt_min hmT_pos zero_lt_one
      obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_rpow_atTop hγ0).eventually_gt_atTop ((C + 1) / δ₀))
      obtain ⟨t, ht_ge, htle⟩ := hfreq (max T₁ T_eff)
      have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht_ge
      have ht_Teff : T_eff ≤ t := (le_max_right _ _).trans ht_ge
      have ht_one : 1 ≤ t := ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_left _ _))).trans ht_Teff
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
      have hv₀_mem : v₀ ∈ {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t} :=
        ⟨hv₀Γ, norm_pos_iff.mpr hv₀_ne, (le_max_right _ _).trans ht_Teff⟩
      let S_t := {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}
      have hS_t_fin : S_t.Finite := finite_mem_and_norm_pos_and_norm_le Γ t
      obtain ⟨x, hx_mem, hxmin⟩ := Set.exists_min_image S_t (formsGeomMean L) hS_t_fin ⟨v₀, hv₀_mem⟩
      have hx_eq : formsIrrationalityMeasure L Γ t = formsGeomMean L x := by
        rw [formsIrrationalityMeasure_def]
        exact le_antisymm (csInf_le (bddBelow_image_formsGeomMean L _) ⟨x, hx_mem, rfl⟩)
          (le_csInf ⟨_, ⟨v₀, hv₀_mem, rfl⟩⟩ fun y ⟨z, hz, hy⟩ ↦ hy ▸ hxmin z hz)
      have ht_pow_gt : (C + 1) / δ₀ < t ^ γ := hT₁ t ht_T₁
      have hx_small : formsGeomMean L x < δ₀ := by
        have h1 : t ^ γ * formsGeomMean L x ≤ C := by rwa [← hx_eq]
        have h2 : formsGeomMean L x ≤ C / t ^ γ :=
          (le_div_iff₀' (Real.rpow_pos_of_pos ht_pos _)).mpr h1
        have h3 : C / t ^ γ < (C + 1) / t ^ γ := by gcongr; linarith
        have h4 : (C + 1) / t ^ γ < δ₀ := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
          rw [div_lt_iff₀ hδ₀] at ht_pow_gt
          linarith
        exact h2.trans_lt (h3.trans h4)
      have hx_nBT : T_eff < ‖x‖ := by
        by_contra! hx_le
        have hx_in : x ∈ BT := ⟨hx_mem.1, hx_mem.2.1, hx_le⟩
        have h1 : δ₀ ≤ formsGeomMean L x := (min_le_left mT 1).trans (hmT x hx_in)
        linarith
      have hxR : R ≤ ‖x‖ := (((le_max_left _ _).trans (le_max_left _ _)).trans
        (le_max_left _ _)).trans hx_nBT.le
      have hxT : T ≤ ‖x‖ := (((le_max_right _ _).trans (le_max_left _ _)).trans
        (le_max_left _ _)).trans hx_nBT.le
      have hxRε : R_ε ≤ ‖x‖ := (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)).trans hx_nBT.le
      have hxmin_coord : min |x 0| |x 1| < 1 := by
        by_contra hnmin
        have h1 : δ₀ ≤ formsGeomMean L x := (min_le_right mT 1).trans (hnot_coord x hx_mem.1
          ((le_max_right R₁ R₂).trans hxR) hnmin)
        linarith
      have hpow_mono : ‖x‖ ^ γ ≤ t ^ γ := Real.rpow_le_rpow (norm_nonneg x) hx_mem.2.2 hγ0.le
      have hx_gamma : ‖x‖ ^ γ * formsGeomMean L x ≤ C + 1 := by
        have h1 : ‖x‖ ^ γ * formsGeomMean L x ≤ t ^ γ * formsGeomMean L x :=
          mul_le_mul_of_nonneg_right hpow_mono (formsGeomMean_nonneg L x)
        have h1' : ‖x‖ ^ γ * formsGeomMean L x ≤ t ^ γ * formsIrrationalityMeasure L Γ t :=
          h1.trans_eq (by rw [hx_eq])
        linarith [htle]
      have hS0 : K₁ * (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) ≤
          formsGeomMean L x := hforms_S0_lb x hxR hxmin_coord
      have hx_norm_pos : 0 < ‖x‖ := hx_mem.2.1
      have hcoord_bd : (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) ≤
          ((C + 1) / K₁) * ‖x‖ ^ (-γ) := by
        calc (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2))
            ≤ formsGeomMean L x / K₁ := (le_div_iff₀' hK₁).mpr hS0
          _ ≤ ((C + 1) * ‖x‖ ^ (-γ)) / K₁ := by
              gcongr
              rw [Real.rpow_neg hx_norm_pos.le,
                le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx_norm_pos _)]
              linarith [mul_comm (‖x‖ ^ γ) (formsGeomMean L x)]
          _ = ((C + 1) / K₁) * ‖x‖ ^ (-γ) := by ring
      have hcoord_sq_bd : coordGeomMean x ^ 2 * ‖x‖ ^ n ≤
          (((C + 1) / K₁) * ‖x‖ ^ (-γ)) ^ ((n : ℝ) + 2) := by
        have hpos_exp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        have h1 := Real.rpow_le_rpow (by positivity) hcoord_bd hpos_exp.le
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hpos_exp.ne', Real.rpow_one] at h1
        exact h1
      have hcoord_two : coordGeomMean x ≤
          ((C + 1) / K₁) ^ (((n : ℝ) + 2) / 2) *
            ‖x‖ ^ (-((((n : ℝ) + 2) * γ + (n : ℝ)) / 2)) := by
        have hdiv_step : coordGeomMean x ^ 2 ≤
            ((C + 1) / K₁) ^ ((n : ℝ) + 2) * ‖x‖ ^ (-(((n : ℝ) + 2) * γ + (n : ℝ))) := by
          have h1 : coordGeomMean x ^ 2 ≤
              ((((C + 1) / K₁) * ‖x‖ ^ (-γ)) ^ ((n : ℝ) + 2)) * ‖x‖ ^ (-(n : ℝ)) := by
            have hpow_neg_n : ‖x‖ ^ (-(n : ℝ)) = (‖x‖ ^ (n : ℝ))⁻¹ :=
              Real.rpow_neg hx_norm_pos.le n
            rw [hpow_neg_n, le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx_norm_pos _), Real.rpow_natCast]
            exact hcoord_sq_bd
          refine h1.trans_eq ?_
          rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx_norm_pos.le,
            mul_assoc, ← Real.rpow_add hx_norm_pos]
          congr 2; ring
        have hsqrt := Real.rpow_le_rpow (sq_nonneg _) hdiv_step (by positivity : (0 : ℝ) ≤ 1 / 2)
        have hsq_half : (coordGeomMean x ^ 2) ^ ((1 : ℝ) / 2) = coordGeomMean x := by
          rw [← Real.rpow_natCast (coordGeomMean x) 2, ← Real.rpow_mul (coordGeomMean_nonneg x)]
          norm_num
        rw [hsq_half, Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hx_norm_pos.le] at hsqrt
        refine hsqrt.trans_eq ?_
        congr 2 <;> ring
      have hR_eps_bd : M₁ ≤ ‖x‖ ^ ε_exp := hR_ε ‖x‖ hxRε
      refine ⟨‖x‖, hxT, ?_⟩
      have hirr_le : irrationalityMeasure Γ ‖x‖ ≤ coordGeomMean x :=
        irrationalityMeasure_le_of_mem hx_mem.1 hx_norm_pos le_rfl
      calc ‖x‖ ^ α * irrationalityMeasure Γ ‖x‖
          ≤ ‖x‖ ^ α * coordGeomMean x :=
            mul_le_mul_of_nonneg_left hirr_le (Real.rpow_nonneg hx_norm_pos.le _)
        _ ≤ ‖x‖ ^ α * (M₁ * ‖x‖ ^ (-((((n : ℝ) + 2) * γ + (n : ℝ)) / 2))) :=
            mul_le_mul_of_nonneg_left hcoord_two (Real.rpow_nonneg hx_norm_pos.le _)
        _ = M₁ * (‖x‖ ^ α * ‖x‖ ^ (-((((n : ℝ) + 2) * γ + (n : ℝ)) / 2))) := by ring
        _ = M₁ * ‖x‖ ^ (-ε_exp) := by
            rw [← Real.rpow_add hx_norm_pos]
            congr 2; dsimp [ε_exp]; ring
        _ ≤ ‖x‖ ^ ε_exp * ‖x‖ ^ (-ε_exp) :=
            mul_le_mul_of_nonneg_right hR_eps_bd (Real.rpow_nonneg hx_norm_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hx_norm_pos, add_neg_cancel, Real.rpow_zero]
  -- Part 2: Lower bound `max 0 ((2 * δ - n) / (n + 2)) ≤ formsDiophantineExponent L Γ`
  have hlb_zero : (0 : EReal) ≤ formsDiophantineExponent L Γ := by
    refine le_sSup ⟨0, ?_, rfl⟩
    change Filter.liminf (fun t : ℝ ↦
      ENNReal.ofReal (t ^ (0 : ℝ) * formsIrrationalityMeasure L Γ t)) Filter.atTop < ⊤
    rw [liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
    refine ⟨formsGeomMean L v₀ + 1,
      add_pos_of_nonneg_of_pos (formsGeomMean_nonneg L v₀) zero_lt_one,
      fun T ↦ ⟨max T ‖v₀‖, le_max_left _ _, ?_⟩⟩
    rw [Real.rpow_zero, one_mul]
    have hle := @formsIrrationalityMeasure_le_of_mem n L Γ (max T ‖v₀‖) v₀ hv₀Γ
      (norm_pos_iff.mpr hv₀_ne) (le_max_right T ‖v₀‖)
    linarith
  have hlb_frac :
      (((2 * δ - (n : ℝ)) / ((n : ℝ) + 2) : ℝ) : EReal) ≤ formsDiophantineExponent L Γ := by
    refine ereal_coe_le_of_forall_lt' fun γ hγ ↦ ?_
    by_cases hγ0 : γ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hγ0).trans hlb_zero
    · push Not at hγ0
      have hα_lt : (((n : ℝ) + 2) * γ + (n : ℝ)) / 2 < δ := by
        have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        rw [lt_div_iff₀ hn2] at hγ
        linarith
      let α : ℝ := ((((n : ℝ) + 2) * γ + (n : ℝ)) / 2 + δ) / 2
      have hα_gt : (((n : ℝ) + 2) * γ + (n : ℝ)) / 2 < α := by dsimp [α]; linarith
      have hα_lt_δ : α < δ := by dsimp [α]; linarith
      have hα_pos : 0 < α := by
        have : 0 ≤ (((n : ℝ) + 2) * γ + (n : ℝ)) / 2 := by positivity
        linarith
      have hω_gt : (α : EReal) < diophantineExponent Γ := by
        rw [hω, EReal.coe_lt_coe_iff]; exact hα_lt_δ
      have hfreq_Γ :
          ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, t ^ α * irrationalityMeasure Γ t ≤ C := by
        have hlt_top :
            Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ α * irrationalityMeasure Γ t))
              Filter.atTop < ⊤ := by
          rw [diophantineExponent_def] at hω_gt
          obtain ⟨e, ⟨α', hα'_mem, rfl⟩, hlt_e⟩ := lt_sSup_iff.mp hω_gt
          rw [Set.mem_ofPred_eq, liminf_rpow_mul_irrationalityMeasure_lt_top_iff] at hα'_mem
          obtain ⟨C', hC'pos, hfreq'⟩ := hα'_mem
          have hα_lt' : α < α' := EReal.coe_lt_coe_iff.mp hlt_e
          rw [liminf_rpow_mul_irrationalityMeasure_lt_top_iff]
          refine ⟨C', hC'pos, fun T ↦ ?_⟩
          obtain ⟨t, ht, htle⟩ := hfreq' (max T 1)
          have ht1 : 1 ≤ t := (le_max_right T 1).trans ht
          refine ⟨t, (le_max_left T 1).trans ht, ?_⟩
          calc t ^ α * irrationalityMeasure Γ t
              ≤ t ^ α' * irrationalityMeasure Γ t :=
                mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le ht1 hα_lt'.le)
                  (irrationalityMeasure_nonneg Γ t)
            _ ≤ C' := htle
        exact (liminf_rpow_mul_irrationalityMeasure_lt_top_iff Γ α).mp hlt_top
      obtain ⟨C, hCpos, hfreq_Γ⟩ := hfreq_Γ
      have hcoord_lt_top : ∀ x ∈ Γ, x ≠ 0 → 0 < coordGeomMean x := fun x hxΓ hx0 ↦ by
        by_contra! hle
        have h0 : coordGeomMean x = 0 := le_antisymm hle (coordGeomMean_nonneg x)
        exact hω_ne_top
          (diophantineExponent_eq_top_of_exists_coordGeomMean_eq_zero Γ ⟨x, hxΓ, hx0, h0⟩)
      refine le_sSup ⟨γ, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
      let K₂ : ℝ := c₂ ^ ((1 : ℝ) / ((n : ℝ) + 2))
      have hK₂ : 0 < K₂ := by positivity
      let ε₂ : ℝ := (2 * (α - (((n : ℝ) + 2) * γ + (n : ℝ)) / 2)) / ((n : ℝ) + 2)
      have hε₂ : 0 < ε₂ := by positivity
      let C₂ : ℝ := K₂ * (C + 1) ^ ((2 : ℝ) / ((n : ℝ) + 2))
      have hC₂_pos : 0 < C₂ := by positivity
      refine ⟨1, zero_lt_one, fun T ↦ ?_⟩
      obtain ⟨R_ε₂, hR_ε₂⟩ := Filter.eventually_atTop.mp
        ((tendsto_rpow_atTop hε₂).eventually_ge_atTop C₂)
      let T_eff : ℝ := max (max (max R T) (max R_ε₂ 1)) ‖v₀‖
      let BT := {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ T_eff}
      have hBT_fin : BT.Finite := finite_mem_and_norm_pos_and_norm_le Γ T_eff
      obtain ⟨mT, hmT_pos, hmT⟩ : ∃ mT : ℝ, 0 < mT ∧ ∀ x ∈ BT, mT ≤ coordGeomMean x := by
        rcases BT.eq_empty_or_nonempty with hempty | hne
        · exact ⟨1, zero_lt_one, fun x hx ↦ by simp [hempty] at hx⟩
        · obtain ⟨w, hw, hwmin⟩ := Set.exists_min_image BT coordGeomMean hBT_fin hne
          exact ⟨coordGeomMean w, hcoord_lt_top w hw.1 (norm_pos_iff.mp hw.2.1), hwmin⟩
      let δ₁ : ℝ := min mT 1
      have hδ₁ : 0 < δ₁ := lt_min hmT_pos zero_lt_one
      obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
        ((tendsto_rpow_atTop hα_pos).eventually_gt_atTop ((C + 1) / δ₁))
      obtain ⟨t, ht_ge, htle⟩ := hfreq_Γ (max T₁ T_eff)
      have ht_T₁ : T₁ ≤ t := (le_max_left _ _).trans ht_ge
      have ht_Teff : T_eff ≤ t := (le_max_right _ _).trans ht_ge
      have ht_one : 1 ≤ t := ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_left _ _))).trans ht_Teff
      have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
      have hv₀_mem : v₀ ∈ {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t} :=
        ⟨hv₀Γ, norm_pos_iff.mpr hv₀_ne, (le_max_right _ _).trans ht_Teff⟩
      let S_t := {x : Fin 2 → ℝ | x ∈ Γ ∧ 0 < ‖x‖ ∧ ‖x‖ ≤ t}
      have hS_t_fin : S_t.Finite := finite_mem_and_norm_pos_and_norm_le Γ t
      obtain ⟨x, hx_mem, hxmin⟩ := Set.exists_min_image S_t coordGeomMean hS_t_fin ⟨v₀, hv₀_mem⟩
      have hx_eq : irrationalityMeasure Γ t = coordGeomMean x := by
        rw [irrationalityMeasure_def]
        exact le_antisymm (csInf_le (bddBelow_image_coordGeomMean _) ⟨x, hx_mem, rfl⟩)
          (le_csInf ⟨_, ⟨v₀, hv₀_mem, rfl⟩⟩ fun y ⟨z, hz, hy⟩ ↦ hy ▸ hxmin z hz)
      have hx_small : coordGeomMean x < δ₁ := by
        have h1 : t ^ α * coordGeomMean x ≤ C := by rwa [← hx_eq]
        have h2 : coordGeomMean x ≤ C / t ^ α :=
          (le_div_iff₀' (Real.rpow_pos_of_pos ht_pos _)).mpr h1
        have h3 : C / t ^ α < (C + 1) / t ^ α := by gcongr; linarith
        have ht_pow := hT₁ t ht_T₁
        have h4 : (C + 1) / t ^ α < δ₁ := by
          rw [div_lt_iff₀ (Real.rpow_pos_of_pos ht_pos _)]
          rw [div_lt_iff₀ hδ₁] at ht_pow
          linarith
        exact h2.trans_lt (h3.trans h4)
      have hx_nBT : T_eff < ‖x‖ := by
        by_contra! hx_le
        have hx_in : x ∈ BT := ⟨hx_mem.1, hx_mem.2.1, hx_le⟩
        have h1 : δ₁ ≤ coordGeomMean x := (min_le_left mT 1).trans (hmT x hx_in)
        linarith
      have hxR : R ≤ ‖x‖ := (((le_max_left _ _).trans (le_max_left _ _)).trans
        (le_max_left _ _)).trans hx_nBT.le
      have hxT : T ≤ ‖x‖ := (((le_max_right _ _).trans (le_max_left _ _)).trans
        (le_max_left _ _)).trans hx_nBT.le
      have hxRε₂ : R_ε₂ ≤ ‖x‖ := (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _)).trans hx_nBT.le
      have hx_norm_pos : 0 < ‖x‖ := hx_mem.2.1
      have hmin_coord : min |x 0| |x 1| < 1 := by
        by_contra! hnmin
        have h0 : 1 ≤ |x 0| := le_trans hnmin (min_le_left _ _)
        have h1 : 1 ≤ |x 1| := le_trans hnmin (min_le_right _ _)
        have hsq : 1 ≤ coordGeomMean x ^ 2 := by
          rw [hcoord_sq, abs_mul]
          nlinarith
        have hge : 1 ≤ coordGeomMean x := by nlinarith [coordGeomMean_nonneg x]
        have hlt1 : coordGeomMean x < 1 := hx_small.trans_le (min_le_right mT 1)
        linarith
      have hpow_mono : ‖x‖ ^ α ≤ t ^ α := Real.rpow_le_rpow (norm_nonneg x) hx_mem.2.2 hα_pos.le
      have hx_alpha : coordGeomMean x ≤ (C + 1) * ‖x‖ ^ (-α) := by
        have h1 : ‖x‖ ^ α * coordGeomMean x ≤ t ^ α * coordGeomMean x :=
          mul_le_mul_of_nonneg_right hpow_mono (coordGeomMean_nonneg x)
        have h1' : ‖x‖ ^ α * coordGeomMean x ≤ t ^ α * irrationalityMeasure Γ t := by
          rw [hx_eq]; exact h1
        have h2 : coordGeomMean x * ‖x‖ ^ α ≤ C + 1 := by
          calc coordGeomMean x * ‖x‖ ^ α = ‖x‖ ^ α * coordGeomMean x := mul_comm _ _
            _ ≤ C := h1'.trans htle
            _ ≤ C + 1 := by linarith
        rwa [Real.rpow_neg hx_norm_pos.le,
          le_mul_inv_iff₀ (Real.rpow_pos_of_pos hx_norm_pos _)]
      have hS0 : formsGeomMean L x ≤
          K₂ * (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) :=
        hforms_S0_ub x hxR hmin_coord
      have hprod_le : coordGeomMean x ^ 2 * ‖x‖ ^ n ≤
          (C + 1) ^ 2 * ‖x‖ ^ ((n : ℝ) - 2 * α) := by
        have hsq : coordGeomMean x ^ 2 ≤ ((C + 1) * ‖x‖ ^ (-α)) ^ 2 :=
          pow_le_pow_left₀ (coordGeomMean_nonneg x) hx_alpha 2
        calc coordGeomMean x ^ 2 * ‖x‖ ^ n
            ≤ ((C + 1) * ‖x‖ ^ (-α)) ^ 2 * ‖x‖ ^ n :=
              mul_le_mul_of_nonneg_right hsq (pow_nonneg hx_norm_pos.le n)
          _ = (C + 1) ^ 2 * ((‖x‖ ^ (-α)) ^ 2 * ‖x‖ ^ (n : ℝ)) := by
              rw [Real.rpow_natCast]; ring
          _ = (C + 1) ^ 2 * (‖x‖ ^ (-2 * α) * ‖x‖ ^ (n : ℝ)) := by
              rw [← Real.rpow_natCast (‖x‖ ^ (-α)) 2, ← Real.rpow_mul hx_norm_pos.le]
              congr 3; ring
          _ = (C + 1) ^ 2 * ‖x‖ ^ ((n : ℝ) - 2 * α) := by
              rw [← Real.rpow_add hx_norm_pos]; congr 2; ring
      have hforms_bd : formsGeomMean L x ≤ C₂ * ‖x‖ ^ (((n : ℝ) - 2 * α) / ((n : ℝ) + 2)) := by
        calc formsGeomMean L x
            ≤ K₂ * (coordGeomMean x ^ 2 * ‖x‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := hS0
          _ ≤ K₂ * ((C + 1) ^ 2 * ‖x‖ ^ ((n : ℝ) - 2 * α)) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
              gcongr
          _ = K₂ * (((C + 1) ^ 2) ^ ((1 : ℝ) / ((n : ℝ) + 2)) *
                (‖x‖ ^ ((n : ℝ) - 2 * α)) ^ ((1 : ℝ) / ((n : ℝ) + 2))) := by
              rw [Real.mul_rpow (by positivity) (by positivity)]
          _ = C₂ * ‖x‖ ^ (((n : ℝ) - 2 * α) / ((n : ℝ) + 2)) := by
              dsimp [C₂]
              rw [← Real.rpow_natCast (C + 1) 2, ← Real.rpow_mul (by positivity),
                ← Real.rpow_mul hx_norm_pos.le, mul_assoc]
              congr 2
              · congr 1; ring
              · congr 1; ring
      have hR_eps_bd : C₂ ≤ ‖x‖ ^ ε₂ := hR_ε₂ ‖x‖ hxRε₂
      refine ⟨‖x‖, hxT, ?_⟩
      have hpsi_le : formsIrrationalityMeasure L Γ ‖x‖ ≤ formsGeomMean L x :=
        formsIrrationalityMeasure_le_of_mem hx_mem.1 hx_norm_pos le_rfl
      calc ‖x‖ ^ γ * formsIrrationalityMeasure L Γ ‖x‖
          ≤ ‖x‖ ^ γ * formsGeomMean L x :=
            mul_le_mul_of_nonneg_left hpsi_le (Real.rpow_nonneg hx_norm_pos.le _)
        _ ≤ ‖x‖ ^ γ * (C₂ * ‖x‖ ^ (((n : ℝ) - 2 * α) / ((n : ℝ) + 2))) :=
            mul_le_mul_of_nonneg_left hforms_bd (Real.rpow_nonneg hx_norm_pos.le _)
        _ = C₂ * (‖x‖ ^ γ * ‖x‖ ^ (((n : ℝ) - 2 * α) / ((n : ℝ) + 2))) := by ring
        _ = C₂ * ‖x‖ ^ (-ε₂) := by
            rw [← Real.rpow_add hx_norm_pos]
            congr 2; dsimp [ε₂]; field_simp; ring
        _ ≤ ‖x‖ ^ ε₂ * ‖x‖ ^ (-ε₂) :=
            mul_le_mul_of_nonneg_right hR_eps_bd (Real.rpow_nonneg hx_norm_pos.le _)
        _ = 1 := by rw [← Real.rpow_add hx_norm_pos, add_neg_cancel, Real.rpow_zero]
  exact le_antisymm hub_exp (max_le hlb_zero hlb_frac)

end Papers.arxiv_2603_06016
