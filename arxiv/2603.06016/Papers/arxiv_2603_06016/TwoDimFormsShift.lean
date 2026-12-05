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

public import Papers.arxiv_2603_06016.TwoDimForms


/-!
# Two-Dimensional Weak Uniform Exponent and $\mathbf{L}$-Hyperbolic Minima

Formalizes the second part of Section 3 of Oleg N. German's *On the spectrum of Diophantine
exponents of lattices* (`arXiv:2603.06016v1`): Lemma 2 (`formsWeakUniformExponent_eq`),
$\mathbf{L}$-hyperbolic minima (`IsFormsHyperbolicMinimum`, `IsFormsHyperbolicMinimumWRT`),
successive $\mathbf{L}$-hyperbolic minima (`IsSuccessiveFormsHyperbolicMinimaSeq`), and the direct
analogues of Equations (1)--(2) for $\omega_\mathbf{L}(\Gamma)$ and $\bar\omega_\mathbf{L}(\Gamma)$,
under standard Lean axioms. Hyperbolic rotations $D_\tau$ and Lemma 3 live in
`HyperbolicShift.lean`.

## Main declarations

* `Papers.arxiv_2603_06016.formsWeakUniformExponent_eq`: Lemma 2, computing
  $\bar\omega_\mathbf{L}(\Gamma) = (\beta - (n + 1)\beta^{-1}) / (n + 2)$.
* `Papers.arxiv_2603_06016.IsFormsHyperbolicMinimum`,
  `IsFormsHyperbolicMinimumWRT`, `IsSuccessiveFormsHyperbolicMinimaSeq`: $\mathbf{L}$-hyperbolic
  minima and successive $\mathbf{L}$-hyperbolic minima sequences, with existence
  (`exists_isSuccessiveFormsHyperbolicMinimaSeq`).
* `formsDiophantineExponent_eq_sSup_of_isSuccessiveFormsHyperbolicMinimaSeq`,
  `formsWeakUniformExponent_eq_sSup_of_isSuccessiveFormsHyperbolicMinimaSeq`: analogues of
  Equations (1)--(2) expressing $\omega_\mathbf{L}(\Gamma)$ and $\bar\omega_\mathbf{L}(\Gamma)$ in
  terms of successive $\mathbf{L}$-hyperbolic minima.

## Source correspondence

* Section 3, Lemma 2 and unnumbered remark on $\mathbf{L}$-hyperbolic
  minima, lines 415--490 of Oleg N. German, *On the spectrum of Diophantine exponents of lattices*,
  `arXiv:2603.06016v1`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2603_06016

/-! ### Lemma 2: $\bar\omega_{\mathbf{L}}(\Gamma) = \frac{\beta - (n+1)\beta^{-1}}{n+2}$ -/

private theorem limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff {n : ℕ}
    (N : Seminorm ℝ (Fin 2 → ℝ)) (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (γ : ℝ) :
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ T : ℝ, ∀ t ≥ T, t ^ γ * formsIrrationalityMeasureWRT N L Γ t ≤ C :=
  limsup_ofReal_atTop_lt_top_iff' _

private theorem formsWeakUniformExponent_eq_sSup_wrt {n : ℕ}
    (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ v, N v = 0 → v = 0)
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    formsWeakUniformExponent L Γ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.limsup (fun t : ℝ ↦
          ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t)) Filter.atTop < ⊤}) := by
  classical
  obtain ⟨c₂, c₁, hc₂, hc₁, hN_equiv⟩ := exists_pos_norm_bounds_of_seminorm N hN
  have hN_equiv' : ∀ x : Fin 2 → ℝ, N x ≤ c₁ * ‖x‖ ∧ c₂ * ‖x‖ ≤ N x := fun x ↦
    ⟨(hN_equiv x).2, (hN_equiv x).1⟩
  obtain ⟨v₀, hv₀Γ, hv₀_ne⟩ := exists_ne_zero_mem_of_isZLattice (by decide : 1 ≤ 2) Γ
  let T₀ : ℝ := max (c₂ * ‖v₀‖) (max (c₁ * ‖v₀‖) 1)
  have hT₀_pos : 0 < T₀ := by positivity
  have hnorm_pos : ∀ {x : Fin 2 → ℝ}, (0 < N x ↔ 0 < ‖x‖) := fun {x} ↦ by
    constructor <;> intro h
    · exact norm_pos_iff.mpr fun h0 ↦ by simp [h0] at h
    · by_contra! hle
      exact norm_pos_iff.mp h (hN _ (le_antisymm hle (apply_nonneg N _)))
  have hv₀_N_pos : 0 < N v₀ := hnorm_pos.mpr (norm_pos_iff.mpr hv₀_ne)
  have hpsi_equiv : ∀ t : ℝ, T₀ ≤ t →
      formsIrrationalityMeasure L Γ (t / c₂) ≤ formsIrrationalityMeasureWRT N L Γ t ∧
      formsIrrationalityMeasureWRT N L Γ t ≤ formsIrrationalityMeasure L Γ (t / c₁) := by
    intro t ht
    have hv₀_le_t_c1 : ‖v₀‖ ≤ t / c₁ := by
      rw [le_div_iff₀ hc₁]
      have h1 : c₁ * ‖v₀‖ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have hv₀_N_le_t : N v₀ ≤ t := by
      have h1 : N v₀ ≤ c₁ * ‖v₀‖ := (hN_equiv' v₀).1
      have h2 : c₁ * ‖v₀‖ ≤ T₀ := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    constructor
    · refine le_csInf ⟨formsGeomMean L v₀, ⟨v₀, ⟨hv₀Γ, hv₀_N_pos, hv₀_N_le_t⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, ⟨hxΓ, hxpos, hxle⟩, rfl⟩
      refine formsIrrationalityMeasure_le_of_mem hxΓ (hnorm_pos.mp hxpos) ?_
      have h1 : c₂ * ‖x‖ ≤ N x := (hN_equiv' x).2
      rw [le_div_iff₀ hc₂]; linarith
    · refine le_csInf ⟨formsGeomMean L v₀,
        ⟨v₀, ⟨hv₀Γ, norm_pos_iff.mpr hv₀_ne, hv₀_le_t_c1⟩, rfl⟩⟩ ?_
      rintro _ ⟨x, ⟨hxΓ, hxpos, hxle⟩, rfl⟩
      refine formsIrrationalityMeasureWRT_le_of_mem hxΓ (hnorm_pos.mpr hxpos) ?_
      have h1 : N x ≤ c₁ * ‖x‖ := (hN_equiv' x).1
      rw [le_div_iff₀ hc₁] at hxle
      linarith
  rw [formsWeakUniformExponent_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff]
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, hCpos, T, hT⟩ := hγ
    let T' : ℝ := max T₀ (c₁ * max T 1)
    have hc1_pow_pos : 0 < c₁ ^ γ := Real.rpow_pos_of_pos hc₁ γ
    refine ⟨C * c₁ ^ γ + 1, by positivity, T', fun t ht ↦ ?_⟩
    have ht_T₀ : T₀ ≤ t := (le_max_left _ _).trans ht
    have ht_T : T ≤ t / c₁ := by
      have h1 : c₁ * max T 1 ≤ t := (le_max_right _ _).trans ht
      have h2 : max T 1 ≤ t / c₁ := (le_div_iff₀ hc₁).mpr (by linarith)
      exact (le_max_left T 1).trans h2
    have hpsi : formsIrrationalityMeasureWRT N L Γ t ≤ formsIrrationalityMeasure L Γ (t / c₁) :=
      (hpsi_equiv t ht_T₀).2
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht_T₀
    have hpow_eq : t ^ γ = c₁ ^ γ * (t / c₁) ^ γ := by
      rw [Real.div_rpow ht_pos.le hc₁.le, mul_div_cancel₀ _ hc1_pow_pos.ne']
    calc t ^ γ * formsIrrationalityMeasureWRT N L Γ t
        ≤ (c₁ ^ γ * (t / c₁) ^ γ) * formsIrrationalityMeasure L Γ (t / c₁) := by
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg ht_pos.le γ)
      _ = c₁ ^ γ * ((t / c₁) ^ γ * formsIrrationalityMeasure L Γ (t / c₁)) := by ring
      _ ≤ c₁ ^ γ * C := mul_le_mul_of_nonneg_left (hT (t / c₁) ht_T) hc1_pow_pos.le
      _ ≤ C * c₁ ^ γ + 1 := by linarith
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff] at hγ
    obtain ⟨C, hCpos, T, hT⟩ := hγ
    let T' : ℝ := max (T₀ / c₂) (max (T / c₂) 1)
    have hc2_pow_pos : 0 < c₂ ^ (-γ) := Real.rpow_pos_of_pos hc₂ (-γ)
    refine ⟨C * c₂ ^ (-γ) + 1, by positivity, T', fun t ht ↦ ?_⟩
    have ht_T₀ : T₀ ≤ c₂ * t := by
      have h1 : T₀ / c₂ ≤ t := (le_max_left _ _).trans ht
      exact (div_le_iff₀' hc₂).mp h1
    have ht_T : T ≤ c₂ * t := by
      have h1 : T / c₂ ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
      exact (div_le_iff₀' hc₂).mp h1
    have ht_one : 1 ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_one
    have hpsi : formsIrrationalityMeasure L Γ t ≤ formsIrrationalityMeasureWRT N L Γ (c₂ * t) := by
      have h := (hpsi_equiv (c₂ * t) ht_T₀).1
      rwa [mul_div_cancel_left₀ t hc₂.ne'] at h
    have hpow_eq : t ^ γ = c₂ ^ (-γ) * (c₂ * t) ^ γ := by
      rw [Real.mul_rpow hc₂.le ht_pos.le, ← mul_assoc, ← Real.rpow_add hc₂,
        neg_add_cancel, Real.rpow_zero, one_mul]
    calc t ^ γ * formsIrrationalityMeasure L Γ t
        ≤ (c₂ ^ (-γ) * (c₂ * t) ^ γ) * formsIrrationalityMeasureWRT N L Γ (c₂ * t) := by
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg ht_pos.le γ)
      _ = c₂ ^ (-γ) * ((c₂ * t) ^ γ * formsIrrationalityMeasureWRT N L Γ (c₂ * t)) := by ring
      _ ≤ c₂ ^ (-γ) * C := mul_le_mul_of_nonneg_left (hT (c₂ * t) ht_T) hc2_pow_pos.le
      _ ≤ C * c₂ ^ (-γ) + 1 := by linarith

/-- **Lemma 2**: Let $\Gamma \subseteq \mathbb{R}^2$
be a rank $2$ lattice, $\mathbf{L}$ ($n \ge 1$) have nonzero coefficients, pairwise non-proportional
forms, and be logarithmically badly approximable with respect to $\Gamma$. Suppose a sequence
$(\mathbf{x}_k)_{k \in \mathbb{N}}$ of successive hyperbolic minima of $\Gamma$ with respect to
some norm $N$ satisfies $N(\mathbf{x}_{k+1}) \asymp N(\mathbf{x}_k)^\beta$ and
$\Pi(\mathbf{x}_k) \asymp N(\mathbf{x}_k)^{(1-\beta^2)/2}$ with $\beta \ge \sqrt{n+1}$. Then
$\bar\omega_\mathbf{L}(\Gamma) = \frac{\beta - (n+1)\beta^{-1}}{n+2}$. -/
theorem formsWeakUniformExponent_eq {n : ℕ} (hn : 1 ≤ n)
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (hcoeffs : HasNonzeroCoeffs L) (hnonprop : PairwiseNonProportional L)
    (hlogbad : IsLogBadlyApproximable L Γ)
    {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : ∀ v, N v = 0 → v = 0)
    {x : ℕ → Fin 2 → ℝ} (hx : IsSuccessiveHyperbolicMinimaSeq N Γ x)
    {β : ℝ} (hβ : Real.sqrt ((n : ℝ) + 1) ≤ β)
    (hnorm_asymp : ∃ a₁ a₂ : ℝ, 0 < a₁ ∧ 0 < a₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      a₁ * (N (x k)) ^ β ≤ N (x (k + 1)) ∧ N (x (k + 1)) ≤ a₂ * (N (x k)) ^ β)
    (hprod_asymp : ∃ b₁ b₂ : ℝ, 0 < b₁ ∧ 0 < b₂ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      b₁ * (N (x k)) ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean (x k) ∧
        coordGeomMean (x k) ≤ b₂ * (N (x k)) ^ ((1 - β ^ 2) / 2)) :
    formsWeakUniformExponent L Γ =
      (((β - ((n : ℝ) + 1) * β⁻¹) / ((n : ℝ) + 2) : ℝ) : EReal) := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1_gt1 : (1 : ℝ) < (n : ℝ) + 1 := by linarith
  have hsqrt_gt1 : (1 : ℝ) < Real.sqrt ((n : ℝ) + 1) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hβ_gt1 : 1 < β := hsqrt_gt1.trans_le hβ
  have hβ_pos : 0 < β := zero_lt_one.trans hβ_gt1
  have hβ_sq : (n : ℝ) + 1 ≤ β ^ 2 := by
    have h1 : (Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ β ^ 2 := by
      gcongr
    rwa [Real.sq_sqrt (by positivity)] at h1
  let target : ℝ := (β - ((n : ℝ) + 1) * β⁻¹) / ((n : ℝ) + 2)
  have htarget_nonneg : 0 ≤ target := by
    dsimp [target]
    have hnum : 0 ≤ β - ((n : ℝ) + 1) * β⁻¹ := by
      rw [sub_nonneg, mul_inv_le_iff₀ hβ_pos]
      simpa [sq] using hβ_sq
    positivity
  have htarget_eq : (β ^ 2 - ((n : ℝ) + 1)) / (((n : ℝ) + 2) * β) = target := by
    dsimp [target]; field_simp [hβ_pos.ne']
  obtain ⟨c₂N, c₁N, hc₂N, hc₁N, hN_equiv_raw⟩ := exists_pos_norm_bounds_of_seminorm N hN
  have hN_equiv : ∀ v : Fin 2 → ℝ, N v ≤ c₁N * ‖v‖ ∧ c₂N * ‖v‖ ≤ N v := fun v ↦
    ⟨(hN_equiv_raw v).2, (hN_equiv_raw v).1⟩
  obtain ⟨c₁L, c₂L, R₁, hc₁L, hc₂L, hR₁, hcoord_bds⟩ :=
    exists_forms_bounds_on_coord_lt_one L hcoeffs
  obtain ⟨R₂, hR₂, hnot_coord⟩ :=
    exists_formsGeomMean_ge_one_of_not_coord_lt_one hn Γ L hcoeffs hnonprop hlogbad
  obtain ⟨a₁, a₂, ha₁, ha₂, Ka, ha⟩ := hnorm_asymp
  obtain ⟨b₁, b₂, hb₁, hb₂, Kb, hb⟩ := hprod_asymp
  have htendsto : Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop :=
    hx.tendsto_seminorm_atTop hN
  have hNx_pos : ∀ k : ℕ, 0 < N (x k) := fun k ↦ by
    by_contra! hle
    exact (hx.1 k).2.1 (hN _ (le_antisymm hle (apply_nonneg N _)))
  have hnorm_pos : ∀ k : ℕ, 0 < ‖x k‖ := fun k ↦ norm_pos_iff.mpr (hx.1 k).2.1
  have hcoord_sq : ∀ y : Fin 2 → ℝ, coordGeomMean y ^ 2 = |y 0 * y 1| := fun y ↦ by
    rw [coordGeomMean_def, Fin.prod_univ_two, ← abs_mul]
    have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [h2, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat,
      one_div_mul_cancel two_ne_zero, Real.rpow_one]
  have hneg_exp : (1 - β ^ 2) / 2 < 0 := by nlinarith
  obtain ⟨K_S0, hK_S0⟩ : ∃ K_S0 : ℕ, ∀ k ≥ K_S0,
      max R₁ R₂ ≤ ‖x k‖ ∧ min |(x k) 0| |(x k) 1| < 1 ∧
        max 1 (c₁N * max R₁ R₂) ≤ N (x k) := by
    have h1_norm : Tendsto (fun k ↦ ‖x k‖) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop] at htendsto ⊢
      intro B
      obtain ⟨K, hK⟩ := htendsto (c₁N * max B 0)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hle : c₁N * max B 0 ≤ c₁N * ‖x k‖ := (hK k hk).trans (hN_equiv (x k)).1
      exact (le_max_left B 0).trans (le_of_mul_le_mul_left hle hc₁N)
    obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp h1_norm) (max R₁ R₂)
    obtain ⟨K₂, hK₂⟩ := (Filter.tendsto_atTop_atTop.mp htendsto)
      (max (max 1 (c₁N * max R₁ R₂)) ((b₂ + 1) ^ (2 / (β ^ 2 - 1))))
    refine ⟨max (max K₁ K₂) Kb, fun k hk ↦ ⟨hK₁ k ((le_max_left _ _).trans
      ((le_max_left _ _).trans hk)), ?_, ?_⟩⟩
    · have hk2 : K₂ ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
      have hkB : Kb ≤ k := (le_max_right _ _).trans hk
      have hNx1 : 1 ≤ N (x k) := (le_max_left _ _).trans ((le_max_left _ _).trans (hK₂ k hk2))
      have hNx_pow : (b₂ + 1) ^ (2 / (β ^ 2 - 1)) ≤ N (x k) :=
        (le_max_right _ _).trans (hK₂ k hk2)
      have hpow_le : b₂ * (N (x k)) ^ ((1 - β ^ 2) / 2) < 1 := by
        have hpos_exp : 0 < (β ^ 2 - 1) / 2 := by nlinarith
        have hNx_pos_k := hNx_pos k
        have hpow_ge : b₂ + 1 ≤ (N (x k)) ^ ((β ^ 2 - 1) / 2) := by
          have h1 := Real.rpow_le_rpow (by positivity) hNx_pow hpos_exp.le
          rw [← Real.rpow_mul (by positivity)] at h1
          have hcancel : (2 / (β ^ 2 - 1)) * ((β ^ 2 - 1) / 2) = 1 := by
            have hne : β ^ 2 - 1 ≠ 0 := by nlinarith
            field_simp [hne]
          rwa [hcancel, Real.rpow_one] at h1
        have hinv : (N (x k)) ^ ((1 - β ^ 2) / 2) ≤ (b₂ + 1)⁻¹ := by
          have heq : (1 - β ^ 2) / 2 = -((β ^ 2 - 1) / 2) := by ring
          rw [heq, Real.rpow_neg hNx_pos_k.le]
          exact inv_anti₀ (by positivity) hpow_ge
        calc b₂ * (N (x k)) ^ ((1 - β ^ 2) / 2) ≤ b₂ * (b₂ + 1)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv hb₂.le
          _ < 1 := by rw [mul_inv_lt_iff₀ (by positivity)]; linarith
      have hcoord_lt1 : coordGeomMean (x k) < 1 :=
        (hb k hkB).2.trans_lt hpow_le
      by_contra! hnmin
      have h0 : 1 ≤ |(x k) 0| := le_trans hnmin (min_le_left _ _)
      have h1 : 1 ≤ |(x k) 1| := le_trans hnmin (min_le_right _ _)
      have hsq : 1 ≤ coordGeomMean (x k) ^ 2 := by
        rw [hcoord_sq, abs_mul]; nlinarith
      have hge1 : 1 ≤ coordGeomMean (x k) := by nlinarith [coordGeomMean_nonneg (x k)]
      linarith
    · exact (le_max_left _ _).trans (hK₂ k ((le_max_right _ _).trans
        ((le_max_left _ _).trans hk)))
  let K₁L : ℝ := c₁L ^ ((1 : ℝ) / ((n : ℝ) + 2))
  let K₂L : ℝ := c₂L ^ ((1 : ℝ) / ((n : ℝ) + 2))
  have hK₁L : 0 < K₁L := by positivity
  have hK₂L : 0 < K₂L := by positivity
  let κ_lo : ℝ := K₁L * (b₁ ^ 2 * c₁N ^ (-(n : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 2))
  let κ_hi : ℝ := K₂L * (b₂ ^ 2 * c₂N ^ (-(n : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 2))
  have hκ_lo : 0 < κ_lo := by positivity
  have hκ_hi : 0 < κ_hi := by positivity
  let K_star : ℕ := max (max Ka Kb) K_S0
  have hforms_xk_asymp : ∀ k ≥ K_star,
      κ_lo * (N (x k)) ^ (-((β ^ 2 - ((n : ℝ) + 1)) / ((n : ℝ) + 2))) ≤
        formsGeomMean L (x k) ∧
      formsGeomMean L (x k) ≤
        κ_hi * (N (x k)) ^ (-((β ^ 2 - ((n : ℝ) + 1)) / ((n : ℝ) + 2))) := by
    intro k hk
    have hkA : Ka ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    have hkB : Kb ≤ k := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    have hkS0 : K_S0 ≤ k := (le_max_right _ _).trans hk
    obtain ⟨hRxk, hmin_xk, _⟩ := hK_S0 k hkS0
    have hL_bds := hcoord_bds (x k) ((le_max_left R₁ R₂).trans hRxk) hmin_xk
    have hN_xk_pos := hNx_pos k
    have hnorm_xk_pos := hnorm_pos k
    have hcoord_bds_k := hb k hkB
    have hnorm_lo : (N (x k)) / c₁N ≤ ‖x k‖ := (div_le_iff₀' hc₁N).mpr (hN_equiv (x k)).1
    have hnorm_hi : ‖x k‖ ≤ (N (x k)) / c₂N := (le_div_iff₀' hc₂N).mpr (hN_equiv (x k)).2
    have hnorm_n_lo : c₁N ^ (-(n : ℝ)) * (N (x k)) ^ (n : ℝ) ≤ ‖x k‖ ^ n := by
      have h1 : (N (x k) / c₁N) ^ n ≤ ‖x k‖ ^ n :=
        pow_le_pow_left₀ (by positivity) hnorm_lo n
      refine le_trans ?_ h1
      rw [div_pow, ← Real.rpow_natCast c₁N n, ← Real.rpow_natCast (N (x k)) n,
        div_eq_mul_inv, ← Real.rpow_neg hc₁N.le, mul_comm]
    have hnorm_n_hi : ‖x k‖ ^ n ≤ c₂N ^ (-(n : ℝ)) * (N (x k)) ^ (n : ℝ) := by
      have h1 : ‖x k‖ ^ n ≤ (N (x k) / c₂N) ^ n :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_hi n
      refine h1.trans_eq ?_
      rw [div_pow, ← Real.rpow_natCast c₂N n, ← Real.rpow_natCast (N (x k)) n,
        div_eq_mul_inv, ← Real.rpow_neg hc₂N.le, mul_comm]
    have hexp_arith : (2 : ℝ) * ((1 - β ^ 2) / 2) + (n : ℝ) = -(β ^ 2 - ((n : ℝ) + 1)) := by
      ring
    have hpow_merge :
        ((N (x k)) ^ ((1 - β ^ 2) / 2)) ^ 2 * (N (x k)) ^ (n : ℝ) =
          (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1))) := by
      rw [← Real.rpow_natCast ((N (x k)) ^ ((1 - β ^ 2) / 2)) 2,
        ← Real.rpow_mul hN_xk_pos.le, ← Real.rpow_add hN_xk_pos, mul_comm ((1 - β ^ 2) / 2),
        Nat.cast_ofNat, hexp_arith]
    constructor
    · have hinner : b₁ ^ 2 * c₁N ^ (-(n : ℝ)) * (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1))) ≤
          coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n := by
        have hsq : b₁ ^ 2 * ((N (x k)) ^ ((1 - β ^ 2) / 2)) ^ 2 ≤ coordGeomMean (x k) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (by positivity) hcoord_bds_k.1 2
        calc b₁ ^ 2 * c₁N ^ (-(n : ℝ)) * (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))
            = (b₁ ^ 2 * ((N (x k)) ^ ((1 - β ^ 2) / 2)) ^ 2) *
                (c₁N ^ (-(n : ℝ)) * (N (x k)) ^ (n : ℝ)) := by rw [← hpow_merge]; ring
          _ ≤ coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n :=
              mul_le_mul hsq hnorm_n_lo (by positivity) (sq_nonneg _)
      rw [formsGeomMean_def, abs_mul, ← hcoord_sq]
      calc κ_lo * (N (x k)) ^ (-((β ^ 2 - ((n : ℝ) + 1)) / ((n : ℝ) + 2)))
          = K₁L * ((b₁ ^ 2 * c₁N ^ (-(n : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 2)) *
              ((N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))) ^ ((1 : ℝ) / ((n : ℝ) + 2))) := by
            dsimp [κ_lo]
            rw [← Real.rpow_mul hN_xk_pos.le, mul_assoc]
            congr 3; ring
        _ = K₁L * (b₁ ^ 2 * c₁N ^ (-(n : ℝ)) *
              (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
            rw [← Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ K₁L * (coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
            gcongr
        _ = (c₁L * (coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n)) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
            dsimp [K₁L]; rw [← Real.mul_rpow hc₁L.le (by positivity)]
        _ ≤ (coordGeomMean (x k) ^ 2 * |∏ i : Fin n, L i (x k)|) ^
              ((1 : ℝ) / ((n : ℝ) + 2)) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            calc c₁L * (coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n)
                = coordGeomMean (x k) ^ 2 * (c₁L * ‖x k‖ ^ n) := by ring
              _ ≤ coordGeomMean (x k) ^ 2 * |∏ i : Fin n, L i (x k)| :=
                  mul_le_mul_of_nonneg_left hL_bds.1 (sq_nonneg _)
    · have hinner : coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n ≤
          b₂ ^ 2 * c₂N ^ (-(n : ℝ)) * (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1))) := by
        have hsq : coordGeomMean (x k) ^ 2 ≤ b₂ ^ 2 * ((N (x k)) ^ ((1 - β ^ 2) / 2)) ^ 2 := by
          rw [← mul_pow]
          exact pow_le_pow_left₀ (coordGeomMean_nonneg _) hcoord_bds_k.2 2
        calc coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n
            ≤ (b₂ ^ 2 * ((N (x k)) ^ ((1 - β ^ 2) / 2)) ^ 2) *
                (c₂N ^ (-(n : ℝ)) * (N (x k)) ^ (n : ℝ)) :=
              mul_le_mul hsq hnorm_n_hi (pow_nonneg (norm_nonneg _) _) (by positivity)
          _ = b₂ ^ 2 * c₂N ^ (-(n : ℝ)) * (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1))) := by
              rw [← hpow_merge]; ring
      rw [formsGeomMean_def, abs_mul, ← hcoord_sq]
      calc (coordGeomMean (x k) ^ 2 * |∏ i : Fin n, L i (x k)|) ^ ((1 : ℝ) / ((n : ℝ) + 2))
          ≤ (c₂L * (coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n)) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
            refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
            calc coordGeomMean (x k) ^ 2 * |∏ i : Fin n, L i (x k)|
                ≤ coordGeomMean (x k) ^ 2 * (c₂L * ‖x k‖ ^ n) :=
                  mul_le_mul_of_nonneg_left hL_bds.2 (sq_nonneg _)
              _ = c₂L * (coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n) := by ring
        _ = K₂L * (coordGeomMean (x k) ^ 2 * ‖x k‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
            dsimp [K₂L]; rw [Real.mul_rpow hc₂L.le (by positivity)]
        _ ≤ K₂L * (b₂ ^ 2 * c₂N ^ (-(n : ℝ)) *
              (N (x k)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
            gcongr
        _ = κ_hi * (N (x k)) ^ (-((β ^ 2 - ((n : ℝ) + 1)) / ((n : ℝ) + 2))) := by
            dsimp [κ_hi]
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hN_xk_pos.le, mul_assoc]
            congr 3; ring
  have hcoord_pos_all : ∀ z ∈ Γ, z ≠ 0 → 0 < coordGeomMean z := by
    intro z hzΓ hz0
    by_contra! hle
    have hz_zero : coordGeomMean z = 0 := le_antisymm hle (coordGeomMean_nonneg z)
    obtain ⟨k, hk⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) (N z + 1)
    let m : ℕ := max k Kb
    have hm_ge_k : k ≤ m := le_max_left _ _
    have hm_ge_Kb : Kb ≤ m := le_max_right _ _
    have hm_lt : N z < N (x (m + 1)) :=
      lt_of_lt_of_le (by linarith) ((hk m hm_ge_k).trans (hx.2.1.monotone (Nat.le_succ m)))
    have hle_z := hx.coordGeomMean_le_of_seminorm_lt_succ hN m hzΓ hz0 hm_lt
    have hpos_m : 0 < coordGeomMean (x m) :=
      lt_of_lt_of_le (mul_pos hb₁ (Real.rpow_pos_of_pos (hNx_pos m) _)) (hb m hm_ge_Kb).1
    linarith
  have hforms_pos_all : ∀ z ∈ Γ, z ≠ 0 → 0 < formsGeomMean L z := by
    intro z hzΓ hz0
    obtain ⟨ε, hε, c, hc, hbad⟩ := hlogbad
    have hcz : 0 < coordGeomMean z := hcoord_pos_all z hzΓ hz0
    have hz01 : z 0 * z 1 ≠ 0 := by
      intro hprod
      have hsq : coordGeomMean z ^ 2 = 0 := by rw [hcoord_sq, hprod, abs_zero]
      have : coordGeomMean z = 0 := by nlinarith
      linarith
    have hL_ne : ∀ i : Fin n, L i z ≠ 0 := fun i hi ↦ by
      have h1 := hbad i z hzΓ hz0
      rw [hi, abs_zero] at h1
      have hnonneg : 0 ≤ c / (‖z‖ * (Real.log (1 + ‖z‖)) ^ (1 + ε)) := by
        have hzp : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hlp : 0 < Real.log (1 + ‖z‖) := Real.log_pos (by linarith)
        positivity
      linarith
    rw [formsGeomMean_def]
    refine Real.rpow_pos_of_pos (abs_pos.mpr (mul_ne_zero hz01 ?_)) _
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hL_ne i
  let B_bot : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z ∈ Γ ∧ 0 < N z ∧ N z ≤ N (x K_star)}
  have hB_bot_fin : B_bot.Finite :=
    (finite_mem_and_seminorm_le N hN Γ (N (x K_star))).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩
  obtain ⟨m_bot, hm_bot_pos, hm_bot⟩ :
      ∃ m_bot : ℝ, 0 < m_bot ∧ ∀ z ∈ B_bot, m_bot ≤ formsGeomMean L z := by
    rcases B_bot.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hempty] at hz⟩
    · obtain ⟨w, hw, hwmin⟩ := Set.exists_min_image B_bot (formsGeomMean L) hB_bot_fin hne
      have hw0 : w ≠ 0 := fun h0 ↦ by
        have hw' := hw.2.1
        rw [h0, map_zero] at hw'
        exact lt_irrefl 0 hw'
      exact ⟨formsGeomMean L w, hforms_pos_all w hw.1 hw0, hwmin⟩
  let κ_eff : ℝ := min (min m_bot 1) κ_lo
  have hκ_eff : 0 < κ_eff := lt_min (lt_min hm_bot_pos zero_lt_one) hκ_lo
  let exp_L : ℝ := (β ^ 2 - ((n : ℝ) + 1)) / ((n : ℝ) + 2)
  have hexp_L_nn : 0 ≤ exp_L := div_nonneg (sub_nonneg.mpr hβ_sq) (by positivity)
  have hz_lower_any : ∀ k ≥ K_star, ∀ z ∈ Γ, z ≠ 0 → N z < N (x (k + 1)) →
      κ_eff * (N (x k)) ^ (-exp_L) ≤ formsGeomMean L z := by
    intro k hk_star z hzΓ hz0 hzN_lt
    have hkS0 : K_S0 ≤ k := (le_max_right _ _).trans hk_star
    have hNxk_ge1 : 1 ≤ N (x k) := (le_max_left _ _).trans (hK_S0 k hkS0).2.2
    have hpow_le1 : (N (x k)) ^ (-exp_L) ≤ 1 := by
      rw [Real.rpow_neg (hNx_pos k).le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hNxk_ge1 hexp_L_nn)
    by_cases hz_bot : N z ≤ N (x K_star)
    · have hz_in : z ∈ B_bot := by
        refine ⟨hzΓ, ?_, hz_bot⟩
        by_contra! hle
        exact hz0 (hN _ (le_antisymm hle (apply_nonneg N _)))
      calc κ_eff * (N (x k)) ^ (-exp_L) ≤ min m_bot 1 * 1 :=
            mul_le_mul (min_le_left _ _) hpow_le1 (Real.rpow_nonneg (hNx_pos k).le _)
              (by positivity)
        _ ≤ m_bot := by rw [mul_one]; exact min_le_left _ _
        _ ≤ formsGeomMean L z := hm_bot z hz_in
    · push Not at hz_bot
      have hz_norm_large : max R₁ R₂ ≤ ‖z‖ := by
        have hKstar_S0 : K_S0 ≤ K_star := le_max_right _ _
        have hc1_R : c₁N * max R₁ R₂ ≤ N (x K_star) :=
          (le_max_right _ _).trans (hK_S0 K_star hKstar_S0).2.2
        have h1 : c₁N * max R₁ R₂ < c₁N * ‖z‖ :=
          (hc1_R.trans_lt hz_bot).trans_le (hN_equiv z).1
        exact (lt_of_mul_lt_mul_left h1 hc₁N.le).le
      have hex_gt : ∃ j : ℕ, N z < N (x j) := ⟨k + 1, hzN_lt⟩
      let j := Nat.find hex_gt
      have hj_spec : N z < N (x j) := Nat.find_spec hex_gt
      have hj_gt : K_star < j := by
        by_contra! hj_le
        have h1 : N (x j) ≤ N (x K_star) := hx.2.1.monotone hj_le
        linarith
      let m := j - 1
      have hm_ge_star : K_star ≤ m := by omega
      have hmj : m + 1 = j := by omega
      have hm_le : N (x m) ≤ N z := le_of_not_gt (Nat.find_min hex_gt (by omega))
      have hm_lt : N z < N (x (m + 1)) := by rwa [hmj]
      have hm_le_k : m ≤ k := by
        by_contra! hmk
        have h1 : N (x (k + 1)) ≤ N (x m) := hx.2.1.monotone hmk
        linarith
      have hm_le_Nk : N (x m) ≤ N (x k) := hx.2.1.monotone hm_le_k
      have h_rpow_mono : (N (x k)) ^ (-exp_L) ≤ (N (x m)) ^ (-exp_L) := by
        rw [Real.rpow_neg (hNx_pos k).le, Real.rpow_neg (hNx_pos m).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (hNx_pos m) _)
          (Real.rpow_le_rpow (hNx_pos m).le hm_le_Nk hexp_L_nn)
      by_cases hz_S0 : min |z 0| |z 1| < 1
      · have hz_coord : coordGeomMean (x m) ≤ coordGeomMean z :=
          hx.coordGeomMean_le_of_seminorm_lt_succ hN m hzΓ hz0 hm_lt
        have hL_z := (hcoord_bds z ((le_max_left R₁ R₂).trans hz_norm_large) hz_S0).1
        have hz_norm_lo : (N (x m)) / c₁N ≤ ‖z‖ := by
          calc (N (x m)) / c₁N ≤ N z / c₁N := div_le_div_of_nonneg_right hm_le hc₁N.le
            _ ≤ ‖z‖ := (div_le_iff₀' hc₁N).mpr (hN_equiv z).1
        have hnorm_n_z : c₁N ^ (-(n : ℝ)) * (N (x m)) ^ (n : ℝ) ≤ ‖z‖ ^ n := by
          have h1 : (N (x m) / c₁N) ^ n ≤ ‖z‖ ^ n :=
            pow_le_pow_left₀ (by positivity) hz_norm_lo n
          refine le_trans ?_ h1
          rw [div_pow, ← Real.rpow_natCast c₁N n, ← Real.rpow_natCast (N (x m)) n,
            div_eq_mul_inv, ← Real.rpow_neg hc₁N.le, mul_comm]
        have hm_B : Kb ≤ m := (le_max_right _ _).trans ((le_max_left _ _).trans hm_ge_star)
        have hxm_bds := hb m hm_B
        have hpow_merge :
            ((N (x m)) ^ ((1 - β ^ 2) / 2)) ^ 2 * (N (x m)) ^ (n : ℝ) =
              (N (x m)) ^ (-(β ^ 2 - ((n : ℝ) + 1))) := by
          rw [← Real.rpow_natCast ((N (x m)) ^ ((1 - β ^ 2) / 2)) 2,
            ← Real.rpow_mul (hNx_pos m).le, ← Real.rpow_add (hNx_pos m),
            mul_comm ((1 - β ^ 2) / 2), Nat.cast_ofNat]
          congr 1; ring
        have hinner : b₁ ^ 2 * c₁N ^ (-(n : ℝ)) * (N (x m)) ^ (-(β ^ 2 - ((n : ℝ) + 1))) ≤
            coordGeomMean z ^ 2 * ‖z‖ ^ n := by
          have hcoord_xm : b₁ * (N (x m)) ^ ((1 - β ^ 2) / 2) ≤ coordGeomMean z :=
            hxm_bds.1.trans hz_coord
          have hsq : b₁ ^ 2 * ((N (x m)) ^ ((1 - β ^ 2) / 2)) ^ 2 ≤ coordGeomMean z ^ 2 := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hcoord_xm 2
          calc b₁ ^ 2 * c₁N ^ (-(n : ℝ)) * (N (x m)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))
              = (b₁ ^ 2 * ((N (x m)) ^ ((1 - β ^ 2) / 2)) ^ 2) *
                  (c₁N ^ (-(n : ℝ)) * (N (x m)) ^ (n : ℝ)) := by rw [← hpow_merge]; ring
            _ ≤ coordGeomMean z ^ 2 * ‖z‖ ^ n :=
                mul_le_mul hsq hnorm_n_z (by positivity) (sq_nonneg _)
        have hm_lo_z : κ_lo * (N (x m)) ^ (-exp_L) ≤ formsGeomMean L z := by
          rw [formsGeomMean_def, abs_mul, ← hcoord_sq]
          calc κ_lo * (N (x m)) ^ (-exp_L)
              = K₁L * ((b₁ ^ 2 * c₁N ^ (-(n : ℝ))) ^ ((1 : ℝ) / ((n : ℝ) + 2)) *
                  ((N (x m)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))) ^ ((1 : ℝ) / ((n : ℝ) + 2))) := by
                dsimp [κ_lo, exp_L]
                rw [← Real.rpow_mul (hNx_pos m).le, mul_assoc]
                congr 3; ring
            _ = K₁L * (b₁ ^ 2 * c₁N ^ (-(n : ℝ)) *
                  (N (x m)) ^ (-(β ^ 2 - ((n : ℝ) + 1)))) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
                rw [← Real.mul_rpow (by positivity) (by positivity)]
            _ ≤ K₁L * (coordGeomMean z ^ 2 * ‖z‖ ^ n) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
                gcongr
            _ = (c₁L * (coordGeomMean z ^ 2 * ‖z‖ ^ n)) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
                dsimp [K₁L]; rw [← Real.mul_rpow hc₁L.le (by positivity)]
            _ ≤ (coordGeomMean z ^ 2 * |∏ i : Fin n, L i z|) ^ ((1 : ℝ) / ((n : ℝ) + 2)) := by
                refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
                calc c₁L * (coordGeomMean z ^ 2 * ‖z‖ ^ n)
                    = coordGeomMean z ^ 2 * (c₁L * ‖z‖ ^ n) := by ring
                  _ ≤ coordGeomMean z ^ 2 * |∏ i : Fin n, L i z| :=
                      mul_le_mul_of_nonneg_left hL_z (sq_nonneg _)
        calc κ_eff * (N (x k)) ^ (-exp_L) ≤ κ_lo * (N (x m)) ^ (-exp_L) :=
              mul_le_mul (min_le_right _ _) h_rpow_mono
                (Real.rpow_nonneg (hNx_pos k).le _) hκ_lo.le
          _ ≤ formsGeomMean L z := hm_lo_z
      · have hge1 : 1 ≤ formsGeomMean L z :=
          hnot_coord z hzΓ ((le_max_right R₁ R₂).trans hz_norm_large) hz_S0
        calc κ_eff * (N (x k)) ^ (-exp_L) ≤ 1 * 1 :=
              mul_le_mul ((min_le_left _ _).trans (min_le_right _ _)) hpow_le1
                (Real.rpow_nonneg (hNx_pos k).le _) zero_le_one
          _ ≤ formsGeomMean L z := by linarith
  rw [formsWeakUniformExponent_eq_sSup_wrt N hN L Γ]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    rw [EReal.coe_le_coe_iff]
    by_contra! hgt
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff] at hγ
    obtain ⟨C, _, T, hT⟩ := hγ
    have hγ_pos : 0 < γ := htarget_nonneg.trans_lt hgt
    obtain ⟨K_T, hK_T⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) T
    have h_exp_diff : 0 < β * γ - exp_L := by
      have h1 : exp_L < β * γ := by
        have hlt := mul_lt_mul_of_pos_left hgt hβ_pos
        calc exp_L = β * ((β ^ 2 - ((n : ℝ) + 1)) / (((n : ℝ) + 2) * β)) := by
                dsimp [exp_L]; field_simp [hβ_pos.ne']
          _ = β * target := by rw [htarget_eq]
          _ < β * γ := hlt
      linarith
    have h_tend_big : Tendsto (fun k ↦ (N (x k)) ^ (β * γ - exp_L)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop h_exp_diff).comp htendsto
    let M_big : ℝ := (2 ^ γ * C) / (κ_eff * a₁ ^ γ) + 1
    obtain ⟨K_M, hK_M⟩ := (Filter.tendsto_atTop_atTop.mp h_tend_big) M_big
    let k : ℕ := max (max K_star K_T) K_M
    have hk_star : K_star ≤ k := (le_max_left _ _).trans (le_max_left _ _)
    have hk_T : K_T ≤ k := (le_max_right _ _).trans (le_max_left _ _)
    have hk_M : K_M ≤ k := le_max_right _ _
    have hk_A : Ka ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk_star)
    let t : ℝ := max (N (x k)) (N (x (k + 1)) / 2)
    have ht_lo : N (x k) ≤ t := le_max_left _ _
    have ht_hi : t < N (x (k + 1)) :=
      max_lt (hx.2.1 (Nat.lt_succ_self k)) (half_lt_self (hNx_pos (k + 1)))
    have ht_ge_T : T ≤ t := (hK_T k hk_T).trans ht_lo
    have h_ineq := hT t ht_ge_T
    have h_shell_ne : {z : Fin 2 → ℝ | z ∈ Γ ∧ 0 < N z ∧ N z ≤ t}.Nonempty :=
      ⟨x k, (hx.1 k).1, hNx_pos k, ht_lo⟩
    have h_shell_fin : {z : Fin 2 → ℝ | z ∈ Γ ∧ 0 < N z ∧ N z ≤ t}.Finite :=
      (finite_mem_and_seminorm_le N hN Γ t).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩
    obtain ⟨z, hz_mem, hz_min⟩ := Set.exists_min_image
      {z : Fin 2 → ℝ | z ∈ Γ ∧ 0 < N z ∧ N z ≤ t} (formsGeomMean L) h_shell_fin h_shell_ne
    have hpsi_eq : formsIrrationalityMeasureWRT N L Γ t = formsGeomMean L z := by
      rw [formsIrrationalityMeasureWRT_def]
      exact le_antisymm (csInf_le (bddBelow_image_formsGeomMean L _) ⟨z, hz_mem, rfl⟩)
        (le_csInf (h_shell_ne.image _) fun _ ⟨w, hw, hwr⟩ ↦ hwr ▸ hz_min w hw)
    have hz0 : z ≠ 0 := fun h0 ↦ by
      have hz' := hz_mem.2.1
      rw [h0, map_zero] at hz'
      exact lt_irrefl 0 hz'
    have hz_forms := hz_lower_any k hk_star z hz_mem.1 hz0 (hz_mem.2.2.trans_lt ht_hi)
    have ht_pow_ge : (a₁ ^ γ / 2 ^ γ) * (N (x k)) ^ (β * γ) ≤ t ^ γ := by
      have h1 : (a₁ / 2) * (N (x k)) ^ β ≤ t := by
        calc (a₁ / 2) * (N (x k)) ^ β = (a₁ * (N (x k)) ^ β) / 2 := by ring
          _ ≤ N (x (k + 1)) / 2 := div_le_div_of_nonneg_right (ha k hk_A).1 zero_le_two
          _ ≤ t := le_max_right _ _
      have h2 := Real.rpow_le_rpow (by positivity) h1 hγ_pos.le
      refine le_trans ?_ h2
      rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow ha₁.le zero_le_two,
        ← Real.rpow_mul (hNx_pos k).le]
    have hprod_big : C < t ^ γ * formsIrrationalityMeasureWRT N L Γ t := by
      have h_Nk_big : M_big ≤ (N (x k)) ^ (β * γ - exp_L) := hK_M k hk_M
      have h_mul : (2 ^ γ * C) / (κ_eff * a₁ ^ γ) < (N (x k)) ^ (β * γ - exp_L) := by
        dsimp [M_big] at h_Nk_big; linarith
      have h_step : C < (κ_eff * a₁ ^ γ / 2 ^ γ) * (N (x k)) ^ (β * γ - exp_L) := by
        rw [div_lt_iff₀ (by positivity)] at h_mul
        have h2pos : (0 : ℝ) < 2 ^ γ := by positivity
        have hmul' : 2 ^ γ * C < (κ_eff * a₁ ^ γ) * (N (x k)) ^ (β * γ - exp_L) := by
          linarith [mul_comm (κ_eff * a₁ ^ γ) ((N (x k)) ^ (β * γ - exp_L))]
        have hdiv : C < ((κ_eff * a₁ ^ γ) * (N (x k)) ^ (β * γ - exp_L)) / 2 ^ γ :=
          (lt_div_iff₀' h2pos).mpr hmul'
        rwa [mul_div_right_comm] at hdiv
      calc C < (κ_eff * a₁ ^ γ / 2 ^ γ) * (N (x k)) ^ (β * γ - exp_L) := h_step
        _ = ((a₁ ^ γ / 2 ^ γ) * (N (x k)) ^ (β * γ)) * (κ_eff * (N (x k)) ^ (-exp_L)) := by
            have heq_rpow : (N (x k)) ^ (β * γ) * (N (x k)) ^ (-exp_L) =
                (N (x k)) ^ (β * γ - exp_L) := by
              rw [← Real.rpow_add (hNx_pos k), show β * γ + -exp_L = β * γ - exp_L by ring]
            rw [← heq_rpow]; ring
        _ ≤ t ^ γ * formsGeomMean L z :=
            mul_le_mul ht_pow_ge hz_forms (by positivity) (by positivity)
        _ = t ^ γ * formsIrrationalityMeasureWRT N L Γ t := by rw [hpsi_eq]
    exact not_le_of_gt hprod_big h_ineq
  · refine le_sSup ⟨target, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff]
    let T_star : ℝ := max (N (x K_star)) 1
    let C_hi : ℝ := κ_hi * a₂ ^ (exp_L / β) + 1
    refine ⟨C_hi, by positivity, T_star, fun t ht ↦ ?_⟩
    have ht_NxK : N (x K_star) ≤ t := (le_max_left _ _).trans ht
    have ht_Nx0 : N (x 0) ≤ t := (hx.2.1.monotone (Nat.zero_le K_star)).trans ht_NxK
    have ht_pos : 0 < t := lt_of_lt_of_le (hNx_pos 0) ht_Nx0
    have hex : ∃ m : ℕ, t < N (x m) :=
      ((Filter.tendsto_atTop_atTop.mp htendsto) (t + 1)).imp fun m hm ↦ by linarith [hm m le_rfl]
    let m := Nat.find hex
    have hm_spec : t < N (x m) := Nat.find_spec hex
    have hm_gt : K_star < m := by
      by_contra! hm_le
      have h1 : N (x m) ≤ N (x K_star) := hx.2.1.monotone hm_le
      linarith
    let k := m - 1
    have hk_ge_star : K_star ≤ k := by omega
    have hmk : k + 1 = m := by omega
    have htk_lo : N (x k) ≤ t := le_of_not_gt (Nat.find_min hex (by omega))
    have htk_hi : t < N (x (k + 1)) := by rwa [hmk]
    have hk_A : Ka ≤ k := (le_max_left _ _).trans ((le_max_left _ _).trans hk_ge_star)
    have hpsi_le : formsIrrationalityMeasureWRT N L Γ t ≤ formsGeomMean L (x k) :=
      formsIrrationalityMeasureWRT_le_of_mem (hx.1 k).1 (hNx_pos k) htk_lo
    have hforms_hi := (hforms_xk_asymp k hk_ge_star).2
    have hNxk_ge_t : (t / a₂) ^ (1 / β) ≤ N (x k) := by
      have h1 : t / a₂ ≤ (N (x k)) ^ β :=
        (div_le_iff₀' ha₂).mpr (htk_hi.le.trans (ha k hk_A).2)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ 1 / β)
      rwa [← Real.rpow_mul (hNx_pos k).le, mul_one_div_cancel hβ_pos.ne', Real.rpow_one] at h2
    have h_exp_div : exp_L / β = target := by
      dsimp [exp_L]; rw [div_div, htarget_eq]
    have h_rpow_hi : (N (x k)) ^ (-exp_L) ≤ (t / a₂) ^ (-target) := by
      have h1 : (t / a₂) ^ (exp_L / β) ≤ (N (x k)) ^ exp_L := by
        have h2 := Real.rpow_le_rpow (by positivity) hNxk_ge_t hexp_L_nn
        rwa [← Real.rpow_mul (by positivity), one_div_mul_eq_div] at h2
      rw [Real.rpow_neg (hNx_pos k).le, Real.rpow_neg (by positivity), ← h_exp_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (div_pos ht_pos ha₂) _) h1
    have h_target_split : (t / a₂) ^ (-target) = a₂ ^ (exp_L / β) * t ^ (-target) := by
      rw [Real.div_rpow ht_pos.le ha₂.le, Real.rpow_neg ht_pos.le, Real.rpow_neg ha₂.le,
        div_eq_mul_inv, inv_inv, h_exp_div, mul_comm]
    calc t ^ target * formsIrrationalityMeasureWRT N L Γ t
        ≤ t ^ target * formsGeomMean L (x k) :=
          mul_le_mul_of_nonneg_left hpsi_le (Real.rpow_nonneg ht_pos.le _)
      _ ≤ t ^ target * (κ_hi * (N (x k)) ^ (-exp_L)) :=
          mul_le_mul_of_nonneg_left hforms_hi (Real.rpow_nonneg ht_pos.le _)
      _ ≤ t ^ target * (κ_hi * (a₂ ^ (exp_L / β) * t ^ (-target))) := by
          gcongr; exact h_rpow_hi.trans_eq h_target_split
      _ = κ_hi * a₂ ^ (exp_L / β) * (t ^ target * t ^ (-target)) := by ring
      _ = κ_hi * a₂ ^ (exp_L / β) := by
          rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      _ ≤ C_hi := by dsimp [C_hi]; linarith

/-! ### $\mathbf{L}$-Hyperbolic Minima -/

/-- A nonzero vector $\mathbf{x} \in \Gamma$ is an $\mathbf{L}$-hyperbolic minimum of $\Gamma$
(with respect to the supremum norm) if no nonzero $\mathbf{y} \in \Gamma$ satisfies both
$\|\mathbf{y}\| \le \|\mathbf{x}\|$ and $\Pi_\mathbf{L}(\mathbf{y}) <
\Pi_\mathbf{L}(\mathbf{x})$. -/
def IsFormsHyperbolicMinimum {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Prop :=
  x ∈ Γ ∧ x ≠ 0 ∧ ∀ y ∈ Γ, y ≠ 0 → ¬ (‖y‖ ≤ ‖x‖ ∧ formsGeomMean L y < formsGeomMean L x)

theorem isFormsHyperbolicMinimum_def {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    IsFormsHyperbolicMinimum L Γ x ↔
      x ∈ Γ ∧ x ≠ 0 ∧ ∀ y ∈ Γ, y ≠ 0 → ¬ (‖y‖ ≤ ‖x‖ ∧ formsGeomMean L y < formsGeomMean L x) :=
  Iff.rfl

/-- A nonzero vector $\mathbf{x} \in \Gamma$ is an $\mathbf{L}$-hyperbolic minimum of $\Gamma$
with respect to a seminorm $N$ if no nonzero $\mathbf{y} \in \Gamma$ satisfies both
$N(\mathbf{y}) \le N(\mathbf{x})$ and $\Pi_\mathbf{L}(\mathbf{y}) <
\Pi_\mathbf{L}(\mathbf{x})$. -/
def IsFormsHyperbolicMinimumWRT {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Prop :=
  x ∈ Γ ∧ x ≠ 0 ∧ ∀ y ∈ Γ, y ≠ 0 → ¬ (N y ≤ N x ∧ formsGeomMean L y < formsGeomMean L x)

theorem isFormsHyperbolicMinimumWRT_def {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    IsFormsHyperbolicMinimumWRT N L Γ x ↔
      x ∈ Γ ∧ x ≠ 0 ∧ ∀ y ∈ Γ, y ≠ 0 → ¬ (N y ≤ N x ∧ formsGeomMean L y < formsGeomMean L x) :=
  Iff.rfl

@[simp, grind =]
theorem isFormsHyperbolicMinimumWRT_normSeminorm {n : ℕ} (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (x : Fin 2 → ℝ) :
    IsFormsHyperbolicMinimumWRT (normSeminorm ℝ (Fin 2 → ℝ)) L Γ x ↔
      IsFormsHyperbolicMinimum L Γ x :=
  Iff.rfl

private theorem seminorm_pos_iff_forms {N : Seminorm ℝ (Fin 2 → ℝ)}
    (hN : ∀ v, N v = 0 → v = 0) {x : Fin 2 → ℝ} : 0 < N x ↔ x ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, and_iff_right (apply_nonneg N x), Ne]
  exact not_congr ⟨hN x, fun hx ↦ hx ▸ map_zero N⟩

theorem IsFormsHyperbolicMinimumWRT.formsGeomMean_le_of_seminorm_le {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : IsFormsHyperbolicMinimumWRT N L Γ u) (hv : IsFormsHyperbolicMinimumWRT N L Γ v)
    (hle : N u ≤ N v) : formsGeomMean L v ≤ formsGeomMean L u := by
  by_contra! hlt; exact hv.2.2 u hu.1 hu.2.1 ⟨hle, hlt⟩

theorem IsFormsHyperbolicMinimumWRT.formsGeomMean_eq_of_seminorm_eq {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} {u v : Fin 2 → ℝ}
    (hu : IsFormsHyperbolicMinimumWRT N L Γ u) (hv : IsFormsHyperbolicMinimumWRT N L Γ v)
    (heq : N u = N v) : formsGeomMean L u = formsGeomMean L v :=
  le_antisymm (hv.formsGeomMean_le_of_seminorm_le hu heq.ge)
    (hu.formsGeomMean_le_of_seminorm_le hv heq.le)

/-- Below any nonzero lattice vector $\mathbf{y} \in \Gamma$ in a discrete lattice, there exists an
$\mathbf{L}$-hyperbolic minimum $\mathbf{z}$ with $N(\mathbf{z}) \le N(\mathbf{y})$ and
$\Pi_\mathbf{L}(\mathbf{z}) \le \Pi_\mathbf{L}(\mathbf{y})$. -/
theorem exists_isFormsHyperbolicMinimumWRT_le {n : ℕ}
    (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ v, N v = 0 → v = 0)
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ]
    {y : Fin 2 → ℝ} (hyΓ : y ∈ Γ) (hy0 : y ≠ 0) :
    ∃ z : Fin 2 → ℝ, IsFormsHyperbolicMinimumWRT N L Γ z ∧ N z ≤ N y ∧
      formsGeomMean L z ≤ formsGeomMean L y := by
  classical
  let S : Set (Fin 2 → ℝ) := {w : Fin 2 → ℝ | w ∈ Γ ∧ w ≠ 0 ∧ N w ≤ N y}
  have hS_fin : S.Finite :=
    (finite_mem_and_seminorm_le N hN Γ (N y)).subset fun _ hw ↦ ⟨hw.1, hw.2.2⟩
  obtain ⟨z, hzS, hzmin⟩ := Set.exists_min_image S (formsGeomMean L) hS_fin ⟨y, hyΓ, hy0, le_rfl⟩
  refine ⟨z, ⟨hzS.1, hzS.2.1, fun w hwΓ hw0 ⟨hwN, hwlt⟩ ↦ ?_⟩, hzS.2.2,
    hzmin y ⟨hyΓ, hy0, le_rfl⟩⟩
  exact not_le_of_gt hwlt (hzmin w ⟨hwΓ, hw0, hwN.trans hzS.2.2⟩)

/-- A sequence $(\mathbf{x}_k)_{k \in \mathbb{N}}$ in $\Gamma$ is a sequence of successive
$\mathbf{L}$-hyperbolic minima with respect to $N$ if each $\mathbf{x}_k$ is an
$\mathbf{L}$-hyperbolic minimum, $k \mapsto N(\mathbf{x}_k)$ is strictly increasing, and every
$\mathbf{L}$-hyperbolic minimum shares its $(N, \Pi_\mathbf{L})$-invariants with some
$\mathbf{x}_k$. -/
def IsSuccessiveFormsHyperbolicMinimaSeq {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ))
    (x : ℕ → Fin 2 → ℝ) : Prop :=
  (∀ k, IsFormsHyperbolicMinimumWRT N L Γ (x k)) ∧
  StrictMono (fun k ↦ N (x k)) ∧
  (∀ y, IsFormsHyperbolicMinimumWRT N L Γ y →
    ∃ k, N y = N (x k) ∧ formsGeomMean L y = formsGeomMean L (x k))

theorem isSuccessiveFormsHyperbolicMinimaSeq_def {n : ℕ} (N : Seminorm ℝ (Fin 2 → ℝ))
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ))
    (x : ℕ → Fin 2 → ℝ) :
    IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x ↔
      (∀ k, IsFormsHyperbolicMinimumWRT N L Γ (x k)) ∧
      StrictMono (fun k ↦ N (x k)) ∧
      (∀ y, IsFormsHyperbolicMinimumWRT N L Γ y →
        ∃ k, N y = N (x k) ∧ formsGeomMean L y = formsGeomMean L (x k)) := Iff.rfl

private theorem tendsto_seminorm_atTop_forms {N : Seminorm ℝ (Fin 2 → ℝ)}
    (hN : ∀ v, N v = 0 → v = 0) {Γ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Γ]
    {x : ℕ → Fin 2 → ℝ} (hxΓ : ∀ k, x k ∈ Γ) (hmono : StrictMono (fun k ↦ N (x k))) :
    Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro B
  have hfin_val : (N '' {z : Fin 2 → ℝ | z ∈ Γ ∧ N z ≤ B}).Finite :=
    (finite_mem_and_seminorm_le N hN Γ B).image N
  have hfin_idx : {k : ℕ | N (x k) ≤ B}.Finite := by
    refine Set.Finite.of_finite_image (f := fun k ↦ N (x k)) ?_ hmono.injective.injOn
    refine hfin_val.subset ?_
    rintro r ⟨k, hk, rfl⟩
    exact ⟨x k, ⟨hxΓ k, hk⟩, rfl⟩
  obtain ⟨K, hK⟩ := hfin_idx.bddAbove
  refine ⟨K + 1, fun k hk ↦ ?_⟩
  by_contra! hlt
  have hkle : k ≤ K := hK hlt.le
  omega

theorem IsSuccessiveFormsHyperbolicMinimaSeq.tendsto_seminorm_atTop {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Γ] {x : ℕ → Fin 2 → ℝ}
    (hN : ∀ v, N v = 0 → v = 0) (hx : IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x) :
    Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop :=
  tendsto_seminorm_atTop_forms hN (fun k ↦ (hx.1 k).1) hx.2.1

theorem IsSuccessiveFormsHyperbolicMinimaSeq.antitone_formsGeomMean {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} {x : ℕ → Fin 2 → ℝ}
    (hx : IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x) :
    Antitone (fun k ↦ formsGeomMean L (x k)) := fun _ _ hij ↦
  (hx.1 _).formsGeomMean_le_of_seminorm_le (hx.1 _) (hx.2.1.monotone hij)

theorem IsSuccessiveFormsHyperbolicMinimaSeq.formsIrrationalityMeasureWRT_eq {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Γ] {x : ℕ → Fin 2 → ℝ}
    (hN : ∀ v, N v = 0 → v = 0) (hx : IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x)
    (k : ℕ) {t : ℝ} (ht_lo : N (x k) ≤ t) (ht_hi : t < N (x (k + 1))) :
    formsIrrationalityMeasureWRT N L Γ t = formsGeomMean L (x k) := by
  have hxk_pos : 0 < N (x k) := (seminorm_pos_iff_forms hN).mpr (hx.1 k).2.1
  refine le_antisymm (formsIrrationalityMeasureWRT_le_of_mem (hx.1 k).1 hxk_pos ht_lo) ?_
  refine le_csInf (Set.Nonempty.image (formsGeomMean L) ⟨x k, (hx.1 k).1, hxk_pos, ht_lo⟩) ?_
  rintro _ ⟨y, ⟨hyΓ, hypos, hyle⟩, rfl⟩
  obtain ⟨z, hzmin, hzN, hzmean⟩ := exists_isFormsHyperbolicMinimumWRT_le N hN L Γ hyΓ
    ((seminorm_pos_iff_forms hN).mp hypos)
  obtain ⟨m, hzmN, hzmMean⟩ := hx.2.2 z hzmin
  have hmlt : m < k + 1 := hx.2.1.lt_iff_lt.mp (hzmN.symm.trans_le hzN |>.trans_lt
    (hyle.trans_lt ht_hi))
  calc formsGeomMean L (x k) ≤ formsGeomMean L (x m) :=
        hx.antitone_formsGeomMean (Nat.lt_succ_iff.mp hmlt)
    _ = formsGeomMean L z := hzmMean.symm
    _ ≤ formsGeomMean L y := hzmean

/-- Existence of an infinite sequence of successive $\mathbf{L}$-hyperbolic minima whenever
$\Pi_\mathbf{L}$ is positive on nonzero lattice vectors and attains arbitrarily small values on
$\Gamma \setminus \{\mathbf{0}\}$. -/
theorem exists_isSuccessiveFormsHyperbolicMinimaSeq {n : ℕ}
    (Γ : Submodule ℤ (Fin 2 → ℝ)) [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) {N : Seminorm ℝ (Fin 2 → ℝ)}
    (hN : ∀ v, N v = 0 → v = 0)
    (hpos : ∀ v ∈ Γ, v ≠ 0 → 0 < formsGeomMean L v)
    (hsmall : ∀ ε > 0, ∃ v ∈ Γ, v ≠ 0 ∧ formsGeomMean L v < ε) :
    ∃ x : ℕ → Fin 2 → ℝ, IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x := by
  classical
  let M : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | IsFormsHyperbolicMinimumWRT N L Γ y}
  obtain ⟨v₀, hv₀Γ, hv₀0⟩ := exists_ne_zero_mem_of_isZLattice (by decide : 1 ≤ 2) Γ
  obtain ⟨y₀, hy₀M, -, -⟩ := exists_isFormsHyperbolicMinimumWRT_le N hN L Γ hv₀Γ hv₀0
  have hM₀_fin : {y : Fin 2 → ℝ | y ∈ M ∧ N y ≤ N y₀}.Finite :=
    (finite_mem_and_seminorm_le N hN Γ (N y₀)).subset fun _ hy ↦ ⟨hy.1.1, hy.2⟩
  obtain ⟨x₀, ⟨hx₀M, -⟩, hx₀min⟩ :=
    Set.exists_min_image {y : Fin 2 → ℝ | y ∈ M ∧ N y ≤ N y₀} N hM₀_fin ⟨y₀, hy₀M, le_rfl⟩
  have hx₀_le : ∀ y ∈ M, N x₀ ≤ N y := fun y hyM ↦ by
    by_cases hle : N y ≤ N y₀
    · exact hx₀min y ⟨hyM, hle⟩
    · exact (hx₀min y₀ ⟨hy₀M, le_rfl⟩).trans (le_of_not_ge hle)
  have hnext : ∀ B : ℝ, ∃ z ∈ M, B < N z ∧ ∀ y ∈ M, B < N y → N z ≤ N y := by
    intro B
    let SB : Set (Fin 2 → ℝ) := {z : Fin 2 → ℝ | z ∈ Γ ∧ z ≠ 0 ∧ N z ≤ B}
    have hSB_fin : SB.Finite :=
      (finite_mem_and_seminorm_le N hN Γ B).subset fun _ hz ↦ ⟨hz.1, hz.2.2⟩
    have hε : ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ SB, ε ≤ formsGeomMean L z := by
      rcases SB.eq_empty_or_nonempty with hempty | hne
      · exact ⟨1, zero_lt_one, fun z hz ↦ by simp [hempty] at hz⟩
      · obtain ⟨w, hwSB, hwmin⟩ := Set.exists_min_image SB (formsGeomMean L) hSB_fin hne
        exact ⟨formsGeomMean L w, hpos w hwSB.1 hwSB.2.1, hwmin⟩
    obtain ⟨ε, hεpos, hεle⟩ := hε
    obtain ⟨v, hvΓ, hv0, hvlt⟩ := hsmall ε hεpos
    obtain ⟨z₁, hz₁M, -, hz₁mean⟩ := exists_isFormsHyperbolicMinimumWRT_le N hN L Γ hvΓ hv0
    have hz₁B : B < N z₁ := by by_contra! hle; linarith [hεle z₁ ⟨hz₁M.1, hz₁M.2.1, hle⟩]
    let MB : Set (Fin 2 → ℝ) := {y : Fin 2 → ℝ | y ∈ M ∧ B < N y ∧ N y ≤ N z₁}
    have hMB_fin : MB.Finite :=
      (finite_mem_and_seminorm_le N hN Γ (N z₁)).subset fun _ hy ↦ ⟨hy.1.1, hy.2.2⟩
    obtain ⟨z, ⟨hzM, hzB, -⟩, hzmin⟩ := Set.exists_min_image MB N hMB_fin ⟨z₁, hz₁M, hz₁B, le_rfl⟩
    refine ⟨z, hzM, hzB, fun y hyM hyB ↦ ?_⟩
    by_cases hle : N y ≤ N z₁
    · exact hzmin y ⟨hyM, hyB, hle⟩
    · exact (hzmin z₁ ⟨hz₁M, hz₁B, le_rfl⟩).trans (le_of_not_ge hle)
  choose nextFn hnextM hnext_gt hnext_min using hnext
  let x : ℕ → Fin 2 → ℝ := fun k ↦ Nat.rec x₀ (fun _ prev ↦ nextFn (N prev)) k
  have hxM : ∀ k, x k ∈ M := fun k ↦ by
    induction k with | zero => exact hx₀M | succ _ _ => exact hnextM _
  have hx_mono : StrictMono (fun k ↦ N (x k)) :=
    strictMono_nat_of_lt_succ fun k ↦ hnext_gt (N (x k))
  have hx_tendsto : Tendsto (fun k ↦ N (x k)) Filter.atTop Filter.atTop :=
    tendsto_seminorm_atTop_forms hN (fun k ↦ (hxM k).1) hx_mono
  refine ⟨x, hxM, hx_mono, fun y hyM ↦ ?_⟩
  have hex_gt : ∃ m : ℕ, N y < N (x m) :=
    ((Filter.tendsto_atTop_atTop.mp hx_tendsto) (N y + 1)).imp fun m hm ↦ by linarith [hm m le_rfl]
  let m := Nat.find hex_gt
  have hm_spec : N y < N (x m) := Nat.find_spec hex_gt
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    have h0 : N y < N (x 0) := by simpa [hm_zero] using hm_spec
    have hle0 : N (x 0) ≤ N y := hx₀_le y hyM
    linarith
  let k := m - 1
  have hmk : k + 1 = m := Nat.sub_add_cancel hm_pos
  have hkle : N (x k) ≤ N y := le_of_not_gt (Nat.find_min hex_gt (by omega))
  have hyeq : N y = N (x k) := le_antisymm (by
    by_contra! hgt
    have hge : N (x (k + 1)) ≤ N y := hnext_min (N (x k)) y hyM hgt
    rw [hmk] at hge; linarith) hkle
  exact ⟨k, hyeq, hyM.formsGeomMean_eq_of_seminorm_eq (hxM k) hyeq⟩

private theorem liminf_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff {n : ℕ}
    (N : Seminorm ℝ (Fin 2 → ℝ)) (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ))
    (Γ : Submodule ℤ (Fin 2 → ℝ)) (γ : ℝ) :
    Filter.liminf (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t))
        Filter.atTop < ⊤ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, ∃ t ≥ T, t ^ γ * formsIrrationalityMeasureWRT N L Γ t ≤ C := by
  rw [Filter.liminf_eq]
  constructor
  · intro hlt
    set A := sSup {a : ENNReal | ∀ᶠ t in Filter.atTop,
      a ≤ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t)}
    have hA : A ≠ ⊤ := hlt.ne
    let C : ℝ := A.toReal + 1
    have hCpos : 0 < C := by positivity
    refine ⟨C, hCpos, fun T ↦ ?_⟩
    have hnot : ¬ (∀ᶠ t in Filter.atTop, ENNReal.ofReal C ≤
        ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t)) := fun hev ↦ by
      have hle : ENNReal.ofReal C ≤ A := le_sSup hev
      have hLt : A < ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_toReal hA]
        exact (ENNReal.ofReal_lt_ofReal_iff hCpos).mpr (by linarith)
      exact not_lt_of_ge hle hLt
    rw [Filter.eventually_atTop] at hnot; push Not at hnot
    obtain ⟨t, htT, hlt_t⟩ := hnot T
    refine ⟨t, htT, ?_⟩
    by_contra! hgt
    exact not_le_of_gt hlt_t (ENNReal.ofReal_le_ofReal hgt.le)
  · rintro ⟨C, _, hfreq⟩
    refine lt_of_le_of_lt (sSup_le fun a ha ↦ ?_) (ENNReal.ofReal_lt_top (r := C))
    change ∀ᶠ t : ℝ in Filter.atTop, a ≤ ENNReal.ofReal _ at ha
    rw [Filter.eventually_atTop] at ha
    obtain ⟨T, hT⟩ := ha
    obtain ⟨t, htT, hgt⟩ := hfreq T
    exact (hT t htT).trans (ENNReal.ofReal_le_ofReal hgt)

private theorem formsDiophantineExponent_eq_sSup_wrt {n : ℕ}
    (N : Seminorm ℝ (Fin 2 → ℝ)) (hN : ∀ v, N v = 0 → v = 0)
    (L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)) (Γ : Submodule ℤ (Fin 2 → ℝ))
    [DiscreteTopology Γ] [IsZLattice ℝ Γ] :
    formsDiophantineExponent L Γ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        Filter.liminf (fun t : ℝ ↦
          ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t)) Filter.atTop < ⊤}) := by
  classical
  obtain ⟨c₂, c₁, hc₂, hc₁, hN_equiv⟩ := exists_pos_norm_bounds_of_seminorm N hN
  obtain ⟨v₀, hv₀Γ, hv₀_ne⟩ := exists_ne_zero_mem_of_isZLattice (by decide : 1 ≤ 2) Γ
  let T₀ : ℝ := max (c₂ * ‖v₀‖) (max (c₁ * ‖v₀‖) 1)
  have hT₀_pos : 0 < T₀ := by positivity
  have hnorm_pos : ∀ {x : Fin 2 → ℝ}, (0 < N x ↔ 0 < ‖x‖) := fun {x} ↦
    ⟨fun h ↦ norm_pos_iff.mpr ((seminorm_pos_iff_forms hN).mp h),
     fun h ↦ (seminorm_pos_iff_forms hN).mpr (norm_pos_iff.mp h)⟩
  have hv₀_N_pos : 0 < N v₀ := hnorm_pos.mpr (norm_pos_iff.mpr hv₀_ne)
  have hpsi_equiv : ∀ t : ℝ, T₀ ≤ t →
      formsIrrationalityMeasure L Γ (t / c₂) ≤ formsIrrationalityMeasureWRT N L Γ t ∧
      formsIrrationalityMeasureWRT N L Γ t ≤ formsIrrationalityMeasure L Γ (t / c₁) := by
    intro t ht
    have hv₀_le_t_c1 : ‖v₀‖ ≤ t / c₁ := (le_div_iff₀ hc₁).mpr
      (by linarith [(le_max_left _ _).trans ((le_max_right _ _).trans ht)])
    have hv₀_N_le_t : N v₀ ≤ t := (hN_equiv v₀).2.trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
    refine ⟨le_csInf ⟨formsGeomMean L v₀, ⟨v₀, ⟨hv₀Γ, hv₀_N_pos, hv₀_N_le_t⟩, rfl⟩⟩ ?_,
      le_csInf ⟨formsGeomMean L v₀, ⟨v₀, ⟨hv₀Γ, norm_pos_iff.mpr hv₀_ne, hv₀_le_t_c1⟩, rfl⟩⟩ ?_⟩
    · rintro _ ⟨x, ⟨hxΓ, hxpos, hxle⟩, rfl⟩
      refine formsIrrationalityMeasure_le_of_mem hxΓ (hnorm_pos.mp hxpos) ?_
      rw [le_div_iff₀ hc₂]; linarith [(hN_equiv x).1]
    · rintro _ ⟨x, ⟨hxΓ, hxpos, hxle⟩, rfl⟩
      refine formsIrrationalityMeasureWRT_le_of_mem hxΓ (hnorm_pos.mpr hxpos) ?_
      rw [le_div_iff₀ hc₁] at hxle; linarith [(hN_equiv x).2]
  rw [formsDiophantineExponent_def]
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he; refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff]
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff] at hγ
    obtain ⟨C, _, hfreq⟩ := hγ
    have hc1_pow : 0 < c₁ ^ γ := Real.rpow_pos_of_pos hc₁ γ
    refine ⟨C * c₁ ^ γ + 1, by positivity, fun T ↦ ?_⟩
    obtain ⟨s, hs, hsC⟩ := hfreq (max (T / c₁) (T₀ / c₁ + 1))
    let t := c₁ * s
    have ht_T₀ : T₀ ≤ t := by
      have h1 : T₀ / c₁ < s := by linarith [(le_max_right _ _).trans hs]
      exact ((div_lt_iff₀' hc₁).mp h1).le
    have ht_pos : 0 < t := lt_of_lt_of_le hT₀_pos ht_T₀
    have ht_T : T ≤ t := (div_le_iff₀' hc₁).mp ((le_max_left _ _).trans hs)
    have hdiv_t : t / c₁ = s := mul_div_cancel_left₀ s hc₁.ne'
    have hpsi : formsIrrationalityMeasureWRT N L Γ t ≤ formsIrrationalityMeasure L Γ s := by
      simpa [hdiv_t] using (hpsi_equiv t ht_T₀).2
    have hpow_eq : t ^ γ = c₁ ^ γ * s ^ γ := by
      have hs_pos : 0 < s := by
        rw [← hdiv_t]; exact div_pos ht_pos hc₁
      exact Real.mul_rpow hc₁.le hs_pos.le
    refine ⟨t, ht_T, ?_⟩
    calc t ^ γ * formsIrrationalityMeasureWRT N L Γ t
        ≤ (c₁ ^ γ * s ^ γ) * formsIrrationalityMeasure L Γ s := by
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg ht_pos.le γ)
      _ = c₁ ^ γ * (s ^ γ * formsIrrationalityMeasure L Γ s) := by ring
      _ ≤ c₁ ^ γ * C := mul_le_mul_of_nonneg_left hsC hc1_pow.le
      _ ≤ C * c₁ ^ γ + 1 := by linarith
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he; refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasure_lt_top_iff]
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff] at hγ
    obtain ⟨C, _, hfreq⟩ := hγ
    have hc2_pow : 0 < c₂ ^ (-γ) := Real.rpow_pos_of_pos hc₂ (-γ)
    refine ⟨C * c₂ ^ (-γ) + 1, by positivity, fun T ↦ ?_⟩
    obtain ⟨s, hs, hsC⟩ := hfreq (max (c₂ * T) (max T₀ 1))
    let t := s / c₂
    have hs_T₀ : T₀ ≤ s := (le_max_left T₀ 1).trans ((le_max_right _ _).trans hs)
    have hs_pos : 0 < s := lt_of_lt_of_le hT₀_pos hs_T₀
    have ht_pos : 0 < t := div_pos hs_pos hc₂
    have ht_T : T ≤ t := (le_div_iff₀' hc₂).mpr ((le_max_left _ _).trans hs)
    have hpsi : formsIrrationalityMeasure L Γ t ≤ formsIrrationalityMeasureWRT N L Γ s :=
      (hpsi_equiv s hs_T₀).1
    have hpow_eq : t ^ γ = c₂ ^ (-γ) * s ^ γ := by
      rw [Real.div_rpow hs_pos.le hc₂.le, div_eq_mul_inv, ← Real.rpow_neg hc₂.le, mul_comm]
    refine ⟨t, ht_T, ?_⟩
    calc t ^ γ * formsIrrationalityMeasure L Γ t
        ≤ (c₂ ^ (-γ) * s ^ γ) * formsIrrationalityMeasureWRT N L Γ s := by
          rw [← hpow_eq]
          exact mul_le_mul_of_nonneg_left hpsi (Real.rpow_nonneg ht_pos.le γ)
      _ = c₂ ^ (-γ) * (s ^ γ * formsIrrationalityMeasureWRT N L Γ s) := by ring
      _ ≤ c₂ ^ (-γ) * C := mul_le_mul_of_nonneg_left hsC hc2_pow.le
      _ ≤ C * c₂ ^ (-γ) + 1 := by linarith

private theorem exists_index_seminorm_interval_forms {n : ℕ} {N : Seminorm ℝ (Fin 2 → ℝ)}
    {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)} {Γ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Γ]
    {x : ℕ → Fin 2 → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x) {t : ℝ} (ht : N (x 0) ≤ t) :
    ∃ k : ℕ, N (x k) ≤ t ∧ t < N (x (k + 1)) := by
  classical
  have hex : ∃ m : ℕ, t < N (x m) :=
    ((Filter.tendsto_atTop_atTop.mp (hx.tendsto_seminorm_atTop hN)) (t + 1)).imp
      fun m hm ↦ by linarith [hm m le_rfl]
  let m := Nat.find hex
  have hm_spec : t < N (x m) := Nat.find_spec hex
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := Nat.eq_zero_of_not_pos hm0
    have h0 : t < N (x 0) := by simpa [hm_zero] using hm_spec
    linarith
  refine ⟨m - 1, le_of_not_gt (Nat.find_min hex (Nat.sub_lt hm_pos zero_lt_one)), ?_⟩
  have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
  rwa [hm1]

private theorem ereal_coe_le_of_forall_lt_forms {γ : ℝ} {M : EReal}
    (h : ∀ δ : ℝ, δ < γ → (δ : EReal) ≤ M) : (γ : EReal) ≤ M := by
  by_contra! hlt
  induction M using EReal.rec with
  | bot => exact not_le_of_gt (EReal.bot_lt_coe (γ - 1)) (h (γ - 1) (by linarith))
  | coe m =>
    have hm : m < γ := EReal.coe_lt_coe_iff.mp hlt
    have hmid := EReal.coe_le_coe_iff.mp (h ((m + γ) / 2) (by linarith))
    linarith
  | top => exact not_top_lt hlt

/-- Analogue of Equation (1) for $\mathbf{L}$-hyperbolic minima (Section 3 Remark): along any
sequence $(\mathbf{x}_k)_{k \in \mathbb{N}}$ of successive $\mathbf{L}$-hyperbolic minima of a
full-rank lattice $\Gamma \subseteq \mathbb{R}^2$,
$\omega_\mathbf{L}(\Gamma) = \sup\{\gamma \in \mathbb{R} \mid \forall K,\, \exists k \ge K,\,
\Pi_\mathbf{L}(\mathbf{x}_k) \le N(\mathbf{x}_k)^{-\gamma}\}$. -/
theorem formsDiophantineExponent_eq_sSup_of_isSuccessiveFormsHyperbolicMinimaSeq {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {x : ℕ → Fin 2 → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x) :
    formsDiophantineExponent L Γ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        ∀ K : ℕ, ∃ k ≥ K, formsGeomMean L (x k) ≤ (N (x k)) ^ (-γ)}) := by
  rw [formsDiophantineExponent_eq_sSup_wrt N hN L Γ]
  let R₁ : Set ℝ := {γ : ℝ | ∀ K : ℕ, ∃ k ≥ K, formsGeomMean L (x k) ≤ (N (x k)) ^ (-γ)}
  have htendsto := hx.tendsto_seminorm_atTop hN
  have hneg_mem_R₁ : ∀ δ : ℝ, δ < 0 → δ ∈ R₁ := fun δ hδ K ↦ by
    have hrpow_tendsto : Tendsto (fun k ↦ (N (x k)) ^ (-δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (neg_pos.mpr hδ)).comp htendsto
    obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) (formsGeomMean L (x 0))
    exact ⟨max K K₁, le_max_left K K₁,
      (hx.antitone_formsGeomMean (Nat.zero_le _)).trans (hK₁ _ (le_max_right K K₁))⟩
  have hzero_le_RHS : (0 : EReal) ≤ sSup ((fun γ : ℝ ↦ (γ : EReal)) '' R₁) :=
    ereal_coe_le_of_forall_lt_forms fun δ hδ ↦ le_sSup ⟨δ, hneg_mem_R₁ δ hδ, rfl⟩
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine ereal_coe_le_of_forall_lt_forms fun δ hδ ↦ ?_
    by_cases hδ0 : δ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hδ0).trans hzero_le_RHS
    · push Not at hδ0
      have hγpos : 0 < γ := hδ0.trans hδ
      refine le_sSup ⟨δ, fun K ↦ ?_, rfl⟩
      rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff] at hγ
      obtain ⟨C, _, hfreq⟩ := hγ
      have hrpow_tendsto : Tendsto (fun m ↦ (N (x m)) ^ (γ - δ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hδ)).comp htendsto
      obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) C
      let K₂ := max K K₁
      obtain ⟨t, ht, htle⟩ := hfreq (N (x K₂))
      have ht0 : N (x 0) ≤ t := (hx.2.1.monotone (Nat.zero_le K₂)).trans ht
      obtain ⟨k, htk_lo, htk_hi⟩ := exists_index_seminorm_interval_forms hN hx ht0
      have hk_ge_K₂ : K₂ ≤ k := Nat.lt_succ_iff.mp (hx.2.1.lt_iff_lt.mp (ht.trans_lt htk_hi))
      have hk_pos : 0 < N (x k) := (seminorm_pos_iff_forms hN).mpr (hx.1 k).2.1
      have hpsi : formsIrrationalityMeasureWRT N L Γ t = formsGeomMean L (x k) :=
        hx.formsIrrationalityMeasureWRT_eq hN k htk_lo htk_hi
      have hprod_le : (N (x k)) ^ γ * formsGeomMean L (x k) ≤ (N (x k)) ^ (γ - δ) := by
        calc (N (x k)) ^ γ * formsGeomMean L (x k) ≤ t ^ γ * formsGeomMean L (x k) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hk_pos.le htk_lo hγpos.le)
                (formsGeomMean_nonneg L _)
          _ = t ^ γ * formsIrrationalityMeasureWRT N L Γ t := by rw [hpsi]
          _ ≤ C := htle
          _ ≤ (N (x k)) ^ (γ - δ) := hK₁ k ((le_max_right K K₁).trans hk_ge_K₂)
      refine ⟨k, (le_max_left K K₁).trans hk_ge_K₂, ?_⟩
      have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hk_pos.le (-γ))
      have h1 : (N (x k)) ^ (-γ) * ((N (x k)) ^ γ * formsGeomMean L (x k)) =
          formsGeomMean L (x k) := by
        rw [← mul_assoc, ← Real.rpow_add hk_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have h2 : (N (x k)) ^ (-γ) * (N (x k)) ^ (γ - δ) = (N (x k)) ^ (-δ) := by
        rw [← Real.rpow_add hk_pos]; ring_nf
      rwa [h1, h2] at hmul
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he; refine le_sSup ⟨γ, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, liminf_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff]
    refine ⟨1, zero_lt_one, fun T ↦ ?_⟩
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) T
    obtain ⟨k, hkK, hkle⟩ := hγ K
    let t : ℝ := N (x k)
    have ht_pos : 0 < t := (seminorm_pos_iff_forms hN).mpr (hx.1 k).2.1
    have hpsi : formsIrrationalityMeasureWRT N L Γ t = formsGeomMean L (x k) :=
      hx.formsIrrationalityMeasureWRT_eq hN k le_rfl (hx.2.1 (Nat.lt_succ_self k))
    refine ⟨t, hK k hkK, ?_⟩
    calc t ^ γ * formsIrrationalityMeasureWRT N L Γ t = t ^ γ * formsGeomMean L (x k) := by
          rw [hpsi]
      _ ≤ t ^ γ * t ^ (-γ) := mul_le_mul_of_nonneg_left hkle (Real.rpow_nonneg ht_pos.le γ)
      _ = 1 := by rw [← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero]

/-- Analogue of Equation (2) for $\mathbf{L}$-hyperbolic minima (Section 3 Remark): along any
sequence $(\mathbf{x}_k)_{k \in \mathbb{N}}$ of successive $\mathbf{L}$-hyperbolic minima of a
full-rank lattice $\Gamma \subseteq \mathbb{R}^2$,
$\bar\omega_\mathbf{L}(\Gamma) = \sup\{\gamma \in \mathbb{R} \mid \exists K,\, \forall k \ge K,\,
\Pi_\mathbf{L}(\mathbf{x}_k) \le N(\mathbf{x}_{k+1})^{-\gamma}\}$. -/
theorem formsWeakUniformExponent_eq_sSup_of_isSuccessiveFormsHyperbolicMinimaSeq {n : ℕ}
    {N : Seminorm ℝ (Fin 2 → ℝ)} {L : Fin n → ((Fin 2 → ℝ) →ₗ[ℝ] ℝ)}
    {Γ : Submodule ℤ (Fin 2 → ℝ)} [DiscreteTopology Γ] [IsZLattice ℝ Γ]
    {x : ℕ → Fin 2 → ℝ} (hN : ∀ v, N v = 0 → v = 0)
    (hx : IsSuccessiveFormsHyperbolicMinimaSeq N L Γ x) :
    formsWeakUniformExponent L Γ =
      sSup ((fun γ : ℝ ↦ (γ : EReal)) '' {γ : ℝ |
        ∃ K : ℕ, ∀ k ≥ K, formsGeomMean L (x k) ≤ (N (x (k + 1))) ^ (-γ)}) := by
  rw [formsWeakUniformExponent_eq_sSup_wrt N hN L Γ]
  let S₂ : Set ℝ := {γ : ℝ |
    Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal (t ^ γ * formsIrrationalityMeasureWRT N L Γ t))
      Filter.atTop < ⊤}
  let R₂ : Set ℝ := {γ : ℝ |
    ∃ K : ℕ, ∀ k ≥ K, formsGeomMean L (x k) ≤ (N (x (k + 1))) ^ (-γ)}
  have htendsto := hx.tendsto_seminorm_atTop hN
  have hneg_mem_R₂ : ∀ δ : ℝ, δ < 0 → δ ∈ R₂ := fun δ hδ ↦ by
    have hrpow_tendsto : Tendsto (fun k ↦ (N (x k)) ^ (-δ)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (neg_pos.mpr hδ)).comp htendsto
    obtain ⟨K, hK⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) (formsGeomMean L (x 0))
    exact ⟨K, fun k hk ↦ (hx.antitone_formsGeomMean (Nat.zero_le k)).trans (hK (k + 1) (by omega))⟩
  have hzero_le_RHS : (0 : EReal) ≤ sSup ((fun γ : ℝ ↦ (γ : EReal)) '' R₂) :=
    ereal_coe_le_of_forall_lt_forms fun δ hδ ↦ le_sSup ⟨δ, hneg_mem_R₂ δ hδ, rfl⟩
  have hzero_mem_S₂ : (0 : ℝ) ∈ S₂ := by
    rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff]
    have hx0_pos : 0 < N (x 0) := (seminorm_pos_iff_forms hN).mpr (hx.1 0).2.1
    refine ⟨formsGeomMean L (x 0) + 1,
      add_pos_of_nonneg_of_pos (formsGeomMean_nonneg L _) zero_lt_one,
      N (x 0), fun t ht ↦ ?_⟩
    have hle := formsIrrationalityMeasureWRT_le_of_mem (L := L) (hx.1 0).1 hx0_pos ht
    rw [Real.rpow_zero, one_mul]; linarith
  refine le_antisymm ?_ ?_
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    refine ereal_coe_le_of_forall_lt_forms fun δ hδ ↦ ?_
    by_cases hδ0 : δ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hδ0).trans hzero_le_RHS
    · push Not at hδ0
      have hγpos : 0 < γ := hδ0.trans hδ
      refine le_sSup ⟨δ, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff] at hγ
      obtain ⟨C, _, T, hT⟩ := hγ
      obtain ⟨K₁, hK₁⟩ := (Filter.tendsto_atTop_atTop.mp htendsto) T
      have hrpow_tendsto : Tendsto (fun m ↦ (N (x m)) ^ (γ - δ)) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop (sub_pos.mpr hδ)).comp htendsto
      obtain ⟨K₂, hK₂⟩ := (Filter.tendsto_atTop_atTop.mp hrpow_tendsto) (2 ^ γ * C)
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hk₁ : K₁ ≤ k := (le_max_left K₁ K₂).trans hk
      have hk₂ : K₂ ≤ k + 1 := ((le_max_right K₁ K₂).trans hk).trans (Nat.le_succ k)
      have hxk1_pos : 0 < N (x (k + 1)) := (seminorm_pos_iff_forms hN).mpr (hx.1 (k + 1)).2.1
      let t : ℝ := max (N (x k)) (N (x (k + 1)) / 2)
      have ht_lo : N (x k) ≤ t := le_max_left _ _
      have ht_hi : t < N (x (k + 1)) :=
        max_lt (hx.2.1 (Nat.lt_succ_self k)) (half_lt_self hxk1_pos)
      have hpsi : formsIrrationalityMeasureWRT N L Γ t = formsGeomMean L (x k) :=
        hx.formsIrrationalityMeasureWRT_eq hN k ht_lo ht_hi
      have hhalf_rpow : (N (x (k + 1))) ^ γ / 2 ^ γ ≤ t ^ γ := by
        rw [← Real.div_rpow hxk1_pos.le zero_le_two]
        exact Real.rpow_le_rpow (by positivity) (le_max_right _ _) hγpos.le
      have hdiv : ((N (x (k + 1))) ^ γ / 2 ^ γ) * formsGeomMean L (x k) ≤ C := by
        calc ((N (x (k + 1))) ^ γ / 2 ^ γ) * formsGeomMean L (x k)
            ≤ t ^ γ * formsGeomMean L (x k) :=
              mul_le_mul_of_nonneg_right hhalf_rpow (formsGeomMean_nonneg L _)
          _ = t ^ γ * formsIrrationalityMeasureWRT N L Γ t := by rw [hpsi]
          _ ≤ C := hT t ((hK₁ k hk₁).trans ht_lo)
      have hmul2 : (N (x (k + 1))) ^ γ * formsGeomMean L (x k) ≤ 2 ^ γ * C := by
        have h2pos : (0 : ℝ) < 2 ^ γ := by positivity
        calc (N (x (k + 1))) ^ γ * formsGeomMean L (x k)
            = 2 ^ γ * (((N (x (k + 1))) ^ γ / 2 ^ γ) * formsGeomMean L (x k)) := by
              field_simp [h2pos.ne']
          _ ≤ 2 ^ γ * C := mul_le_mul_of_nonneg_left hdiv h2pos.le
      have hprod_le :
          (N (x (k + 1))) ^ γ * formsGeomMean L (x k) ≤ (N (x (k + 1))) ^ (γ - δ) :=
        hmul2.trans (hK₂ (k + 1) hk₂)
      have hmul := mul_le_mul_of_nonneg_left hprod_le (Real.rpow_nonneg hxk1_pos.le (-γ))
      have h1 : (N (x (k + 1))) ^ (-γ) * ((N (x (k + 1))) ^ γ * formsGeomMean L (x k)) =
          formsGeomMean L (x k) := by
        rw [← mul_assoc, ← Real.rpow_add hxk1_pos, neg_add_cancel, Real.rpow_zero, one_mul]
      have h2 : (N (x (k + 1))) ^ (-γ) * (N (x (k + 1))) ^ (γ - δ) = (N (x (k + 1))) ^ (-δ) := by
        rw [← Real.rpow_add hxk1_pos]; ring_nf
      rwa [h1, h2] at hmul
  · refine sSup_le fun e ⟨γ, hγ, he⟩ ↦ ?_
    subst he
    by_cases hγ0 : γ ≤ 0
    · exact (EReal.coe_le_coe_iff.mpr hγ0).trans (le_sSup ⟨0, hzero_mem_S₂, rfl⟩)
    · push Not at hγ0
      refine le_sSup ⟨γ, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, limsup_rpow_mul_formsIrrationalityMeasureWRT_lt_top_iff]
      obtain ⟨K, hK⟩ := hγ
      refine ⟨1, zero_lt_one, N (x K), fun t ht ↦ ?_⟩
      have ht0 : N (x 0) ≤ t := (hx.2.1.monotone (Nat.zero_le K)).trans ht
      obtain ⟨k, htk_lo, htk_hi⟩ := exists_index_seminorm_interval_forms hN hx ht0
      have hk_ge : K ≤ k := Nat.lt_succ_iff.mp (hx.2.1.lt_iff_lt.mp (ht.trans_lt htk_hi))
      have hxk1_pos : 0 < N (x (k + 1)) := (seminorm_pos_iff_forms hN).mpr (hx.1 (k + 1)).2.1
      have ht_pos : 0 < t := lt_of_lt_of_le ((seminorm_pos_iff_forms hN).mpr (hx.1 0).2.1) ht0
      have hpsi : formsIrrationalityMeasureWRT N L Γ t = formsGeomMean L (x k) :=
        hx.formsIrrationalityMeasureWRT_eq hN k htk_lo htk_hi
      calc t ^ γ * formsIrrationalityMeasureWRT N L Γ t = t ^ γ * formsGeomMean L (x k) := by
            rw [hpsi]
        _ ≤ (N (x (k + 1))) ^ γ * (N (x (k + 1))) ^ (-γ) :=
            mul_le_mul (Real.rpow_le_rpow ht_pos.le htk_hi.le hγ0.le) (hK k hk_ge)
              (formsGeomMean_nonneg L _) (Real.rpow_nonneg hxk1_pos.le γ)
        _ = 1 := by rw [← Real.rpow_add hxk1_pos, add_neg_cancel, Real.rpow_zero]


end Papers.arxiv_2603_06016

