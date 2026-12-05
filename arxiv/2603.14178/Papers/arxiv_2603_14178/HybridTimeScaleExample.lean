module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hafida Abbas, Abdelhalim Azzouz, Gauhar
   Rahman, Khidir Shaib Mohamed, "A fractional variational problem on a continuous-discrete time
   scale: coercivity and weak solvability", arXiv:2603.14178v2, https://arxiv.org/abs/2603.14178.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2603_14178.HybridTimeScaleSetup

/-!
# Weak Formulation, Splitting, and Neumann Compatibility on $\mathbb{T} = [0, 1] \cup \{2, 3\}$

This module formalizes the weak Euler--Lagrange formulation, coupled continuous--discrete system
splitting, and $\lambda = 0$ Neumann compatibility condition from Section 5.1 of Hafida Abbas,
Abdelhalim Azzouz, Gauhar Rahman, and Khidir Shaib Mohamed, *A fractional variational problem on a
continuous-discrete time scale: coercivity and weak solvability* (`arXiv:2603.14178v2`), building
on `HybridTimeScaleSetup`.

## Main declarations

- `Papers.«arxiv-2603.14178».example_minimizer_iff_weak`,
  `Papers.«arxiv-2603.14178».example_weak_iff_splitting`.
- `Papers.«arxiv-2603.14178».integral_timeScaleSource`,
  `Papers.«arxiv-2603.14178».example_neumann_compatibility_iff`.

## Source correspondence

Formalizes Section 5.1 (`\eqref{eq:example-continuous}`, `\eqref{eq:example-discrete-a}`,
`\eqref{eq:example-discrete-b}`, and the $\lambda = 0$ Neumann compatibility condition, lines
797–818 of `A_non_local_transmission.tex`) of Hafida Abbas, Abdelhalim Azzouz, Gauhar Rahman,
and Khidir Shaib Mohamed, *A fractional variational problem on a continuous-discrete time scale:
coercivity and weak solvability* (`arXiv:2603.14178v2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 3. Weak formulation, continuous-discrete splitting, and Neumann compatibility (Section 5.1)
-/

private lemma disc_zero_eq_coeff_two (α : ℝ) (u : HybridSpace 2 α) : u.disc 0 = u.coeff 2 := by
  have h := u.coeff_hybridNodeNat (0 : Fin 2)
  have hn : hybridNodeNat (0 : Fin 2) = 2 := by rw [hybridNodeNat_def]; norm_num
  rw [hn] at h; exact h.symm

private lemma disc_one_eq_coeff_three (α : ℝ) (u : HybridSpace 2 α) : u.disc 1 = u.coeff 3 := by
  have h := u.coeff_hybridNodeNat (1 : Fin 2)
  have hn : hybridNodeNat (1 : Fin 2) = 3 := by rw [hybridNodeNat_def]; norm_num
  rw [hn] at h; exact h.symm

private lemma timeScaleSource_two
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    (timeScaleSource f₀ F G : ℝ → ℝ) (2 : ℝ) = F := by
  have h := hybridL2Equiv_symm_natCast_add_two 2
    (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])) (0 : Fin 2)
  norm_num at h
  rw [timeScaleSource_def]
  exact h

private lemma timeScaleSource_three
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    (timeScaleSource f₀ F G : ℝ → ℝ) (3 : ℝ) = G := by
  have h := hybridL2Equiv_symm_natCast_add_two 2
    (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])) (1 : Fin 2)
  norm_num at h
  rw [timeScaleSource_def]
  exact h

private lemma hybridL2Cont_timeScaleSource
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    hybridL2Cont 2 (timeScaleSource f₀ F G) = f₀ := by
  rw [← hybridL2Equiv_fst, hybridL2Equiv_timeScaleSource]
  rfl

private lemma inner_toHybridL2_timeScale (α : ℝ) (u φ : HybridSpace 2 α) :
    ⟪u.toHybridL2, φ.toHybridL2⟫_ℝ =
      (∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
        u.coeff 2 * φ.coeff 2 + u.coeff 3 * φ.coeff 3 := by
  rw [u.inner_toHybridL2 φ, Fin.sum_univ_two, L2.inner_def, disc_zero_eq_coeff_two,
    disc_one_eq_coeff_three, disc_zero_eq_coeff_two, disc_one_eq_coeff_three]
  have hint : (∫ x in Set.Ioo (0 : ℝ) 1, ⟪(u.cont.toLp : ℝ → ℝ) x, (φ.cont.toLp : ℝ → ℝ) x⟫_ℝ) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hint]
  ring

private lemma inner_timeScaleSource_toHybridL2 (α : ℝ)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ)
    (φ : HybridSpace 2 α) :
    ⟪timeScaleSource f₀ F G, φ.toHybridL2⟫_ℝ =
      (∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
        F * φ.coeff 2 + G * φ.coeff 3 := by
  rw [inner_hybridL2, hybridL2Equiv_timeScaleSource, Fin.sum_univ_two, L2.inner_def]
  have hfst : (hybridL2Equiv 2 φ.toHybridL2).fst = φ.cont.toLp := by
    rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]; rfl
  have hsnd0 : (hybridL2Equiv 2 φ.toHybridL2).snd 0 = φ.coeff 2 := by
    rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]
    exact disc_zero_eq_coeff_two α φ
  have hsnd1 : (hybridL2Equiv 2 φ.toHybridL2).snd 1 = φ.coeff 3 := by
    rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]
    exact disc_one_eq_coeff_three α φ
  rw [hfst, hsnd0, hsnd1]
  have hfst_f : (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])).fst = f₀ := rfl
  have hs0 : (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])).snd.ofLp 0 = F := rfl
  have hs1 : (WithLp.toLp 2 (f₀, WithLp.toLp 2 ![F, G])).snd.ofLp 1 = G := rfl
  rw [hfst_f, hs0, hs1]
  have hint : (∫ x in Set.Ioo (0 : ℝ) 1, ⟪(f₀ : ℝ → ℝ) x, (φ.cont.toLp : ℝ → ℝ) x⟫_ℝ) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hint]
  ring

/-- Section 5.1 specialization of Theorem 3.4:
$u = (v, a, b) \in \mathcal{H}_\alpha(\mathbb{T})$ is the minimizer of $\mathcal{J}$ if and only if
the two-node weak formulation holds for every $\varphi = (\psi, \eta, \zeta) \in
\mathcal{H}_\alpha(\mathbb{T})$. -/
theorem example_minimizer_iff_weak {α lam : ℝ} (hlam : 0 < lam)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ)
    (u : HybridSpace 2 α) :
    (∀ w : HybridSpace 2 α,
        timeScaleFunctional α lam f₀ F G u ≤ timeScaleFunctional α lam f₀ F G w) ↔
      ∀ φ : HybridSpace 2 α,
        timeScaleBilin α u φ +
          lam * ((∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
            u.coeff 2 * φ.coeff 2 + u.coeff 3 * φ.coeff 3) =
        (∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
          F * φ.coeff 2 + G * φ.coeff 3 := by
  have heq : (∀ w : HybridSpace 2 α,
      timeScaleFunctional α lam f₀ F G u ≤ timeScaleFunctional α lam f₀ F G w) ↔
      IsWeakSolution α lam (timeScaleSource f₀ F G) u := by
    simpa only [timeScaleFunctional_def, isMinimizer_iff] using
      isMinimizer_iff_isWeakSolution hlam (timeScaleSource f₀ F G) u
  rw [heq, isWeakSolution_iff_inner]
  simp only [hybridBilin_eq_timeScaleBilin, inner_toHybridL2_timeScale,
    inner_timeScaleSource_toHybridL2]

private lemma integral_interface_split_node (α : ℝ)
    (v ψ : GagliardoH α (Set.Ioo (0 : ℝ) 1)) (a b k : ℝ) (hk : 2 ≤ k) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
      (a - (v.toLp : ℝ → ℝ) x) * (b - (ψ.toLp : ℝ → ℝ) x) /
        |k - x| ^ (1 + 2 * α)) =
    b * (∫ x in Set.Ioo (0 : ℝ) 1,
      (a - (v.toLp : ℝ → ℝ) x) / |k - x| ^ (1 + 2 * α)) -
    ∫ x in Set.Ioo (0 : ℝ) 1,
      (a - (v.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
        |k - x| ^ (1 + 2 * α) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict.mpr (by simp [Real.volume_Ioo])
  let M : ℝ := (min (1 : ℝ) (k ^ (1 + 2 * α)))⁻¹
  have hmin_pos : 0 < min (1 : ℝ) (k ^ (1 + 2 * α)) :=
    lt_min zero_lt_one (Real.rpow_pos_of_pos (by linarith) _)
  have hbound : ∀ x ∈ Set.Ioo (0 : ℝ) 1, (|k - x| ^ (1 + 2 * α))⁻¹ ≤ M := by
    intro x hx
    have hlo : 1 ≤ |k - x| := (by linarith [hx.2] : 1 ≤ k - x).trans (le_abs_self _)
    have hhi : |k - x| ≤ k := by
      rw [abs_of_pos (by linarith [hx.2])]
      linarith [hx.1]
    have hrpow_ge : min (1 : ℝ) (k ^ (1 + 2 * α)) ≤ |k - x| ^ (1 + 2 * α) := by
      rcases le_or_gt 0 (1 + 2 * α) with he | he
      · exact (min_le_left _ _).trans
          (by simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hlo he)
      · exact (min_le_right _ _).trans
          (Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hlo) hhi he.le)
    exact inv_anti₀ hmin_pos hrpow_ge
  have hdiv_int : ∀ g : ℝ → ℝ, Integrable g μ₀ →
      IntegrableOn (fun x ↦ g x / |k - x| ^ (1 + 2 * α)) (Set.Ioo (0 : ℝ) 1) volume := by
    intro g hg
    have haesm : AEStronglyMeasurable (fun x ↦ g x / |k - x| ^ (1 + 2 * α)) μ₀ := by
      simp_rw [div_eq_mul_inv]
      exact hg.aestronglyMeasurable.mul
        (by fun_prop : Measurable
          (fun x : ℝ ↦ (|k - x| ^ (1 + 2 * α))⁻¹)).aestronglyMeasurable
    refine (hg.norm.const_mul M).mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hrpow_pos : 0 < |k - x| ^ (1 + 2 * α) :=
      Real.rpow_pos_of_pos (abs_pos.mpr (by linarith [hx.2])) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hrpow_pos,
      div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
  have h1 : IntegrableOn
      (fun x ↦ b * ((a - (v.toLp : ℝ → ℝ) x) / |k - x| ^ (1 + 2 * α)))
      (Set.Ioo (0 : ℝ) 1) volume :=
    (hdiv_int _ (((memLp_const _).sub (Lp.memLp v.toLp)).integrable one_le_two)).const_mul b
  have h2 : IntegrableOn
      (fun x ↦ (a - (v.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
        |k - x| ^ (1 + 2 * α))
      (Set.Ioo (0 : ℝ) 1) volume :=
    hdiv_int _ (((memLp_const _).sub (Lp.memLp v.toLp)).integrable_mul (Lp.memLp ψ.toLp))
  have hsub := integral_sub h1 h2
  rw [integral_const_mul] at hsub
  refine (integral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans hsub
  ring

/-- Section 5.1 splitting (`\eqref{eq:example-continuous}`, `\eqref{eq:example-discrete-a}`,
`\eqref{eq:example-discrete-b}`, lines 797–813):
$u = (v, a, b) \in \mathcal{H}_\alpha(\mathbb{T})$ satisfies the two-node weak formulation
for every $\varphi = (\psi, \eta, \zeta) \in \mathcal{H}_\alpha(\mathbb{T})$ if and only if the
continuous nonlocal equation and the two scalar discrete balance equations hold. -/
theorem example_weak_iff_splitting (α lam : ℝ)
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ)
    (u : HybridSpace 2 α) :
    (∀ φ : HybridSpace 2 α,
        timeScaleBilin α u φ +
          lam * ((∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
            u.coeff 2 * φ.coeff 2 + u.coeff 3 * φ.coeff 3) =
        (∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
          F * φ.coeff 2 + G * φ.coeff 3) ↔
      (∀ ψ : GagliardoH α (Set.Ioo (0 : ℝ) 1),
        gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.cont ψ -
          2 * (∫ x in Set.Ioo (0 : ℝ) 1,
            (u.coeff 2 - (u.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
              |(2 : ℝ) - x| ^ (1 + 2 * α)) -
          2 * (∫ x in Set.Ioo (0 : ℝ) 1,
            (u.coeff 3 - (u.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
              |(3 : ℝ) - x| ^ (1 + 2 * α)) +
          lam * ∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x =
        ∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x) ∧
      (2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff 2 - (u.cont.toLp : ℝ → ℝ) x) / |(2 : ℝ) - x| ^ (1 + 2 * α)) +
        2 * (u.coeff 2 - u.coeff 3) + lam * u.coeff 2 = F) ∧
      (2 * (∫ x in Set.Ioo (0 : ℝ) 1,
          (u.coeff 3 - (u.cont.toLp : ℝ → ℝ) x) / |(3 : ℝ) - x| ^ (1 + 2 * α)) +
        2 * (u.coeff 3 - u.coeff 2) + lam * u.coeff 3 = G) := by
  have hweak_iff : (∀ φ : HybridSpace 2 α,
      timeScaleBilin α u φ +
        lam * ((∫ x in Set.Ioo (0 : ℝ) 1, (u.cont.toLp : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
          u.coeff 2 * φ.coeff 2 + u.coeff 3 * φ.coeff 3) =
      (∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (φ.cont.toLp : ℝ → ℝ) x) +
        F * φ.coeff 2 + G * φ.coeff 3) ↔
      IsWeakSolution α lam (timeScaleSource f₀ F G) u := by
    rw [isWeakSolution_iff_inner]
    simp only [hybridBilin_eq_timeScaleBilin, inner_toHybridL2_timeScale,
      inner_timeScaleSource_toHybridL2]
  rw [hweak_iff]
  constructor
  · intro hweak
    refine ⟨?_, ?_, ?_⟩
    · intro ψ
      have hcont := weakSolution_continuous_equation α lam (timeScaleSource f₀ F G) hweak ψ
      rw [hybridDiscreteNodes_two, Finset.sum_pair (by decide)] at hcont
      norm_num at hcont
      have hneg : ∀ c k : ℝ,
          (∫ x in Set.Ioo (0 : ℝ) 1,
            ((u.cont.toLp : ℝ → ℝ) x - c) * (ψ.toLp : ℝ → ℝ) x /
              |k - x| ^ (1 + 2 * α)) =
          -(∫ x in Set.Ioo (0 : ℝ) 1,
            (c - (u.cont.toLp : ℝ → ℝ) x) * (ψ.toLp : ℝ → ℝ) x /
              |k - x| ^ (1 + 2 * α)) := fun c k ↦ by
        rw [← integral_neg]; congr 1 with x; ring
      have hf0 : (∫ x in Set.Ioo (0 : ℝ) 1,
            (timeScaleSource f₀ F G : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x) =
          ∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x * (ψ.toLp : ℝ → ℝ) x := by
        refine integral_congr_ae ?_
        have hae := hybridL2Cont_coeFn 2 (timeScaleSource f₀ F G)
        rw [hybridL2Cont_timeScaleSource] at hae
        filter_upwards [hae] with x hx
        rw [hx]
      rw [hneg (u.coeff 2) 2, hneg (u.coeff 3) 3, hf0] at hcont
      linarith
    · have hb2 := weakSolution_discrete_balance α lam (timeScaleSource f₀ F G) hweak
        (by rw [hybridDiscreteNodes_two]; simp : 2 ∈ hybridDiscreteNodes 2)
      rw [hybridDiscreteNodes_two] at hb2
      have herase2 : (({2, 3} : Finset ℕ).erase 2) = {3} := by decide
      rw [herase2, Finset.sum_singleton] at hb2
      norm_num at hb2
      rwa [timeScaleSource_two] at hb2
    · have hb3 := weakSolution_discrete_balance α lam (timeScaleSource f₀ F G) hweak
        (by rw [hybridDiscreteNodes_two]; simp : 3 ∈ hybridDiscreteNodes 2)
      rw [hybridDiscreteNodes_two] at hb3
      have herase3 : (({2, 3} : Finset ℕ).erase 3) = {2} := by decide
      rw [herase3, Finset.sum_singleton] at hb3
      norm_num at hb3
      rwa [timeScaleSource_three] at hb3
  · rintro ⟨hcont, hdisc2, hdisc3⟩
    rw [isWeakSolution_iff_inner]
    intro φ
    rw [hybridBilin_eq_timeScaleBilin, timeScaleBilin_def, inner_toHybridL2_timeScale,
      inner_timeScaleSource_toHybridL2]
    have hc := hcont φ.cont
    have hsplit2 := integral_interface_split_node α u.cont φ.cont (u.coeff 2) (φ.coeff 2) 2 le_rfl
    have hsplit3 :=
      integral_interface_split_node α u.cont φ.cont (u.coeff 3) (φ.coeff 3) 3 (by norm_num)
    rw [hsplit2, hsplit3]
    have hd2 := congrArg (fun z ↦ φ.coeff 2 * z) hdisc2
    have hd3 := congrArg (fun z ↦ φ.coeff 3 * z) hdisc3
    linarith

/-- Section 5.1 Neumann compatibility integral (lines 815–817): for $f = (f_0, F, G)$ on
$\mathbb{T} = [0, 1] \cup \{2, 3\}$, $\int_{\mathbb{T}} f\,d\mu = \int_0^1 f_0(x)\,dx + F + G$.
-/
theorem integral_timeScaleSource
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    ∫ x, (timeScaleSource f₀ F G : ℝ → ℝ) x ∂hybridMeasure 2 =
      (∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x) + F + G := by
  have hint : IntegrableOn (timeScaleSource f₀ F G : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) volume :=
    integrable_hybridMeasure_iff.mp ((Lp.memLp (timeScaleSource f₀ F G)).integrable one_le_two)
  have hcont : (∫ x in Set.Ioo (0 : ℝ) 1, (timeScaleSource f₀ F G : ℝ → ℝ) x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x := by
    have hae := hybridL2Cont_coeFn 2 (timeScaleSource f₀ F G)
    rw [hybridL2Cont_timeScaleSource] at hae
    exact integral_congr_ae hae.symm
  have hdisc :
      (∑ k ∈ hybridDiscreteNodes 2, (timeScaleSource f₀ F G : ℝ → ℝ) (k : ℝ)) = F + G := by
    rw [hybridDiscreteNodes_two, Finset.sum_pair (by decide)]
    simp only [Nat.cast_ofNat]
    rw [timeScaleSource_two, timeScaleSource_three]
  rw [integral_hybridMeasure hint, hcont, hdisc, ← add_assoc]

/-- Section 5.1 Neumann compatibility condition (lines 815–817): when $\lambda = 0$, the single
compatibility condition $\int_{\mathbb{T}} f\,d\mu = 0$ reduces to
$\int_0^1 f_0(x)\,dx + F + G = 0$. -/
theorem example_neumann_compatibility_iff
    (f₀ : Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (F G : ℝ) :
    ∫ x, (timeScaleSource f₀ F G : ℝ → ℝ) x ∂hybridMeasure 2 = 0 ↔
      (∫ x in Set.Ioo (0 : ℝ) 1, (f₀ : ℝ → ℝ) x) + F + G = 0 := by
  rw [integral_timeScaleSource]

end Papers.arxiv_2603_14178
