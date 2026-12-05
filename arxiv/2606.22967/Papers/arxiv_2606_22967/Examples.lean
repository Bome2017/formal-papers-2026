module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kryven, Elena Magnanini, "Spatial
   Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation",
   arXiv:2606.22967v1, https://arxiv.org/abs/2606.22967. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22967.Replicator
public import PaperLib.Analysis.Coagulation.MercerExamples

/-!
# Section 3.1 Examples: Concrete Mercer Spatial Kernels and Smoluchowski Trajectories

This module formalizes Section 3.1 (`main.tex` lines 678--832) of Ivan Kryven and Elena Magnanini,
*Spatial Coagulation Systems with Mercer Kernels: Replicator Dynamics and Gelation*
(`arXiv:2606.22967v1`), instantiating Theorem 3.8 and Corollary 3.9 directly on classical spatial
Smoluchowski trajectories `PreGelationSystem S` across all five Mercer kernel families together with
concrete end-to-end pre-gelation witnesses:

1. **Constant non-spatial recovery (`main.tex:693-697`) & Example 3.10: Rank-one kernel
   (`\label{ex:rank-one-mercer}`, `main.tex:701-709`)**: $G \equiv C$ and $G(x, y) = w(x) w(y)$,
   finite nonnegative linear combinations (`rankOneSumKernel`), maximizer sharpness at
   $p_0 = \delta_{x_0}$, and a `Fin 2` classical Smoluchowski witness with $w = (1, 2)$ and
   $p_0 = (1/2, 1/2)$ where $1/4 \le t_{\mathrm{gel}} \le 4/9 < 1 = (\inf G)^{-1}$.
2. **Example 3.11: Finite-dimensional feature map (`\label{ex:finite-dim-mercer}`,
   `main.tex:710-718`)**: bounded $\psi : \mathcal{S} \to \mathbb{R}^d$ with
   $\langle \psi(x), \psi(y) \rangle \ge 0$, $\alpha(t) = \lVert \sum_x p_t(x) \psi(x) \rVert^2$,
   $\alpha_{\max} = \sup_x \lVert \psi(x) \rVert^2$, and norm-maximizer specialization.
3. **Example 3.12: Translation-invariant cyclic kernel on $\mathbb{Z}/L\mathbb{Z}$
   (`main.tex:720-755`)**: even nonnegative $g : \mathrm{ZMod}\, L \to \mathbb{R}$ with
   $\mathrm{Re}\,\hat{g}(k) \ge 0$, Plancherel formulas for $\alpha(t)$ and $\alpha_{\max} = g(0)$,
   spectral-peak lower bound, and a concrete `ZMod 3` Smoluchowski trajectory.
4. **Example 3.13: Reversible Markov semigroup kernel (`\label{ex:semigroup-mercer}`,
   `main.tex:758-803`)**: $S_s(x, y) = \sqrt{\pi(x)/\pi(y)} P_s(x, y)$ with
   $\alpha_{\max} = \sup_x P_s(x, x) \le 1$, finite-state eigenbasis expansion and three-tier
   spectral gelation bounds, plus a `Fin 2` reversible Markov Smoluchowski witness.
5. **Example 3.14: Radial kernel on a metric space (`\label{ex:radial-mercer}`,
   `main.tex:807-832`)**: $G(x, y) = \kappa(d(x, y))$, Moore--Aronszajn norm
   $\lVert \Phi(x) \rVert_{\mathcal{H}}^2 = \kappa(0)$, Dirac coincidence, strict-decay converse
   ($\kappa$ strictly decreasing on $[0, \infty)$), and a two-point radial Smoluchowski witness.

## Main declarations

* `Papers.arxiv_2606_22967.monodisperseInit`,
  `Papers.arxiv_2606_22967.exists_preGelationSystem_of_probProfile`.
* `Papers.arxiv_2606_22967.PreGelationSystem.constKernel_gelationTime_eq`,
  `Papers.arxiv_2606_22967.constSpatialKernel_finTwo_mercer_witness`,
  `Papers.arxiv_2606_22967.PreGelationSystem.rankOneKernel_gelation`,
  `Papers.arxiv_2606_22967.PreGelationSystem.rankOneKernel_maximizer_sharp`,
  `Papers.arxiv_2606_22967.rankOneKernel_finTwo_strict_improvement_witness`,
  `Papers.arxiv_2606_22967.rankOneSumKernel`,
  `Papers.arxiv_2606_22967.rankOneSumKernel_isMercerKernel`,
  `Papers.arxiv_2606_22967.PreGelationSystem.rankOneSumKernel_gelation`.
* `Papers.arxiv_2606_22967.PreGelationSystem.euclideanFeatureKernel_gelation`,
  `Papers.arxiv_2606_22967.PreGelationSystem.euclideanFeatureKernel_maximizer_bounds`.
* `Papers.arxiv_2606_22967.PreGelationSystem.cyclicKernel_gelation`,
  `Papers.arxiv_2606_22967.cyclicKernel_zmodThree_smoluchowski_witness`.
* `Papers.arxiv_2606_22967.PreGelationSystem.symmMarkovKernel_general_bounds`,
  `Papers.arxiv_2606_22967.PreGelationSystem.symmMarkovKernel_spectral_gelation`,
  `Papers.arxiv_2606_22967.symmMarkovKernel_finTwo_smoluchowski_witness`.
* `Papers.arxiv_2606_22967.PreGelationSystem.radialKernel_gelation`,
  `Papers.arxiv_2606_22967.PreGelationSystem.radialKernel_dirac_and_converse`,
  `Papers.arxiv_2606_22967.radialKernel_strictAntiOn_eq_diag_iff_single`,
  `Papers.arxiv_2606_22967.radialKernel_twoPoint_smoluchowski_witness`.

## Source correspondence

* Constant-kernel recovery & `\label{ex:rank-one-mercer}` (`main.tex:693-709`):
  `PreGelationSystem.constKernel_gelationTime_eq`, `constSpatialKernel_finTwo_mercer_witness`,
  `PreGelationSystem.rankOneKernel_gelation`, `PreGelationSystem.rankOneKernel_maximizer_sharp`,
  `rankOneKernel_finTwo_strict_improvement_witness`, `rankOneSumKernel`,
  `rankOneSumKernel_isMercerKernel`, `PreGelationSystem.rankOneSumKernel_gelation`.
* `\label{ex:finite-dim-mercer}` (`main.tex:710-718`):
  `PreGelationSystem.euclideanFeatureKernel_gelation`,
  `PreGelationSystem.euclideanFeatureKernel_maximizer_bounds`.
* Cyclic kernel on $\mathbb{Z}/L\mathbb{Z}$ (`main.tex:720-755`):
  `PreGelationSystem.cyclicKernel_gelation`, `cyclicKernel_zmodThree_smoluchowski_witness`.
* `\label{ex:semigroup-mercer}` (`main.tex:758-803`):
  `PreGelationSystem.symmMarkovKernel_general_bounds`,
  `PreGelationSystem.symmMarkovKernel_spectral_gelation`,
  `symmMarkovKernel_finTwo_smoluchowski_witness`.
* `\label{ex:radial-mercer}` (`main.tex:807-832`):
  `PreGelationSystem.radialKernel_gelation`, `PreGelationSystem.radialKernel_dirac_and_converse`,
  `radialKernel_strictAntiOn_eq_diag_iff_single`, `radialKernel_twoPoint_smoluchowski_witness`.

## Formalization Notes

* Cyclic kernel (`main.tex:720-755`): under the unitary DFT normalization, Plancherel's identity
  gives $\alpha(t) = \sqrt{L} \sum_k \mathrm{Re}\,\hat{g}(k) |\widehat{p_t}(k)|^2$ and
  $\alpha_{\max} = g(0) = L^{-1/2} \sum_k \mathrm{Re}\,\hat{g}(k) \le \sqrt{L} \max_k
  \mathrm{Re}\,\hat{g}(k)$.
* `\label{ex:semigroup-mercer}` (`main.tex:758-803`): similarity conjugation of a reversible Markov
  semigroup is $S_s(x, y) = \sqrt{\pi(x)/\pi(y)} P_s(x, y)$, whereas
  $P_s(x, y) / \sqrt{\pi(x)\pi(y)}$ is asymmetric when $\pi$ is non-uniform (`Errata.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2606_22967

open Coagulation Filter Function MeasureTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix NNReal Topology ZMod

/-! ### Monodisperse Trajectory Builder from Spatial Probability Profiles -/

section MonodisperseBuilder

variable {S : Type*}

/-- Normalized monodisperse initial configuration supported on monomers with spatial profile
$q_0 : S \to \mathbb{R}$. -/
def monodisperseInit (q₀ : S → ℝ) (i : ℕ+) (x : S) : ℝ :=
  if i = 1 then q₀ x else 0

/-- Unfolding lemma for `monodisperseInit`. -/
theorem monodisperseInit_def (q₀ : S → ℝ) (i : ℕ+) (x : S) :
    monodisperseInit q₀ i x = if i = 1 then q₀ x else 0 := rfl

@[simp]
theorem monodisperseInit_one (q₀ : S → ℝ) (x : S) : monodisperseInit q₀ 1 x = q₀ x := by
  simp [monodisperseInit]

/-- Every probability profile $q_0 \in \Delta(\mathcal{S})$ induces a normalized monodisperse
initial condition (`Coagulation.IsMonodisperseIC`). -/
theorem isMonodisperseIC_monodisperseInit {q₀ : S → ℝ} (hq₀ : IsProbProfile q₀) :
    IsMonodisperseIC (monodisperseInit q₀) := by
  rw [isMonodisperseIC_iff_eq_zero]
  refine ⟨fun i x ↦ ?_, fun i x hi ↦ ?_, by simpa using hq₀.hasSum⟩
  · dsimp [monodisperseInit]; split_ifs; exacts [hq₀.nonneg x, le_rfl]
  · have hne : i ≠ 1 := fun heq ↦ by rw [heq] at hi; change 2 ≤ (1 : ℕ) at hi; omega
    simp [monodisperseInit, hne]

/-- Existence of a maximal classical `PreGelationSystem` on countable $\mathcal{S}$ for any
bounded nonnegative kernel $G$ starting from `monodisperseInit q₀`, with $M_2(0) = 1$
and $p_0 = q_0$. -/
theorem exists_preGelationSystem_of_probProfile [Countable S]
    {G : S → S → ℝ} {B : ℝ} (hG : IsBoundedNonnegKernel G B)
    {q₀ : S → ℝ} (hq₀ : IsProbProfile q₀) :
    ∃ sys : PreGelationSystem S,
      sys.G = G ∧ sys.B = B ∧ sys.lam 0 = monodisperseInit q₀ ∧
      IsMonodisperseIC (sys.lam 0) ∧
      globalMoment sys.lam 2 0 = 1 ∧ normSecondMoment sys.lam 0 = q₀ := by
  obtain ⟨sys, hsysG, hsysB, hsys0, hsysIC, _, _⟩ :=
    exists_unique_preGelationSystem_of_monodisperse hG
      (isMonodisperseIC_monodisperseInit hq₀)
  have hM2_0 : globalMoment sys.lam 2 0 = 1 := hsysIC.globalMoment_eq_one 2
  refine ⟨sys, hsysG, hsysB, hsys0, hsysIC, hM2_0, ?_⟩
  ext x
  rw [normSecondMoment_def, hsysIC.localMoment_eq 2 x, hM2_0, div_one, hsys0, monodisperseInit_one]

private lemma m2_ode_of_eq (sys : PreGelationSystem S) {K : S → S → ℝ} (hK : sys.G = K)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) (x : S) :
    HasDerivWithinAt (fun s ↦ sys.m2Fun s x) (sys.m2Fun t x * kernelMulVec K (sys.m2Fun t) x)
      (preGelInterval (gelationTime sys.lam)) t :=
  hK ▸ sys.m2Fun_hasDerivWithinAt ht x

private lemma M2_ode_of_eq (sys : PreGelationSystem S) {K : S → S → ℝ} (hK : sys.G = K)
    {t : ℝ} (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
    HasDerivWithinAt sys.M2Fun (alphaPayoff K sys.m2Fun sys.M2Fun t * sys.M2Fun t ^ 2)
      (preGelInterval (gelationTime sys.lam)) t :=
  hK ▸ sys.M2Fun_hasDerivWithinAt ht

end MonodisperseBuilder

/-! ### Example 3.10: Constant Non-Spatial Recovery and Rank-One Mercer Kernels -/

section ConstantAndRankOne

variable {S : Type*}

/-- Constant-kernel recovery in Mercer form: for $G(x, y) \equiv C \ge 0$, $\alpha(t) \equiv C$ on
$[0, t_{\mathrm{gel}})$ and $t_{\mathrm{gel}} = (C M_2(0))^{-1}$. -/
theorem PreGelationSystem.constKernel_gelationTime_eq (sys : PreGelationSystem S)
    {C : ℝ} (hC : 0 ≤ C) (hsysG : sys.G = constSpatialKernel C) :
    IsMercerKernel sys.G ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam), effectiveRate sys.G sys.lam t = C) ∧
      gelationTime sys.lam =
        (ENNReal.ofReal C * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ∧
      (0 < C → gelationTime sys.lam = ENNReal.ofReal ((C * globalMoment sys.lam 2 0)⁻¹)) := by
  obtain ⟨hα, hT⟩ := constSpatialKernel_gelationTime_eq (m2 := sys.m2Fun) (M2 := sys.M2Fun)
    hC sys.hgel_pos (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht)
    sys.hM2_init_pos (fun _ ht ↦ m2_ode_of_eq sys hsysG ht) (fun _ ht ↦ M2_ode_of_eq sys hsysG ht)
    sys.hblowup
  simp only [← hsysG, PreGelationSystem.alphaPayoff_eq_effectiveRate,
    PreGelationSystem.M2Fun_apply] at hα hT
  refine ⟨hsysG ▸ constSpatialKernel_isMercerKernel hC, hα, hT, fun hCpos ↦ ?_⟩
  rw [hT, ← ENNReal.ofReal_mul hC, ENNReal.ofReal_inv_of_pos (mul_pos hCpos sys.hM2_init_pos)]

/-- Rank-one Mercer kernel $G(x, y) = w(x) w(y)$ with $0 \le w(x) \le B_w$:
$\alpha(t) = (\sum_x w(x) p_t(x))^2$, $\alpha_{\max} = (\sup_x w(x))^2$, and
$((\sup_x w(x))^2 M_2(0))^{-1} \le t_{\mathrm{gel}} \le
((\sum_x w(x) p_0(x))^2 M_2(0))^{-1}$. -/
theorem PreGelationSystem.rankOneKernel_gelation (sys : PreGelationSystem S)
    {w : S → ℝ} {B_w : ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hw_le : ∀ x, w x ≤ B_w)
    (hsysG : sys.G = rankOneKernel w) :
    IsMercerKernel sys.G ∧
      mercerAlphaMax sys.G = (⨆ x : S, w x) ^ 2 ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        effectiveRate sys.G sys.lam t = (∑' x : S, w x * normSecondMoment sys.lam t x) ^ 2) ∧
      (ENNReal.ofReal ((⨆ x : S, w x) ^ 2) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal ((∑' x : S, w x * normSecondMoment sys.lam 0 x) ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  obtain ⟨hα, hlb, hub⟩ := rankOneKernel_gelationTime_bounds (m2 := sys.m2Fun) (M2 := sys.M2Fun)
    hw_nn hw_le sys.hgel_pos (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht)
    sys.hM2_init_pos (fun _ ht ↦ m2_ode_of_eq sys hsysG ht) (fun _ ht ↦ M2_ode_of_eq sys hsysG ht)
    sys.hblowup
  simp only [← hsysG, PreGelationSystem.alphaPayoff_eq_effectiveRate,
    PreGelationSystem.normProfile_eq_normSecondMoment, PreGelationSystem.M2Fun_apply]
    at hα hlb hub
  exact ⟨hsysG ▸ rankOneKernel_isMercerKernel_of_nonneg hw_nn hw_le,
    hsysG ▸ mercerAlphaMax_rankOneKernel_eq_sq_iSup hw_nn hw_le, hα, hlb, hub⟩

/-- Rank-one maximizer sharpness: if $x_0$ maximizes $w$, then $\alpha_{\max} = w(x_0)^2$, and
$p_0 = \delta_{x_0}$ attains the lower bound $t_{\mathrm{gel}} = (w(x_0)^2 M_2(0))^{-1}$. -/
theorem PreGelationSystem.rankOneKernel_maximizer_sharp [DecidableEq S]
    (sys : PreGelationSystem S) {w : S → ℝ} {x₀ : S}
    (hw_nn : ∀ x, 0 ≤ w x) (hmax : ∀ x, w x ≤ w x₀) (hsysG : sys.G = rankOneKernel w) :
    mercerAlphaMax sys.G = (w x₀) ^ 2 ∧
      (normSecondMoment sys.lam 0 = Pi.single x₀ 1 →
        gelationTime sys.lam =
          (ENNReal.ofReal ((w x₀) ^ 2) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹) := by
  have : Nonempty S := ⟨x₀⟩
  obtain ⟨_, hαmax, _, hlb, hub⟩ := sys.rankOneKernel_gelation hw_nn hmax hsysG
  have hsup : ⨆ x : S, w x = w x₀ :=
    le_antisymm (ciSup_le hmax) (le_ciSup ⟨w x₀, forall_mem_range.2 hmax⟩ x₀)
  rw [hsup] at hαmax hlb
  refine ⟨hαmax, fun hp0 ↦ le_antisymm ?_ hlb⟩
  have hsum : (∑' x : S, w x * normSecondMoment sys.lam 0 x) = w x₀ := by
    rw [hp0]
    have hite : (fun x : S ↦ w x * (Pi.single x₀ (1 : ℝ) : S → ℝ) x) =
        fun x : S ↦ if x = x₀ then w x₀ else 0 := by
      ext x; by_cases hx : x = x₀ <;> simp [hx]
    rw [hite, tsum_ite_eq]
  rwa [hsum] at hub

/-- Concrete `Fin 2` Smoluchowski trajectory for a rank-one Mercer kernel strictly improving the
general upper bound: for $w = (1, 2)$ and $p_0 = (1/2, 1/2)$,
$(\sup G)^{-1} = 1/4 = (\alpha_{\max})^{-1} \le t_{\mathrm{gel}} \le 4/9 < 1 = (\inf G)^{-1}$. -/
theorem rankOneKernel_finTwo_strict_improvement_witness :
    let w : Fin 2 → ℝ := ![1, 2]
    let q₀ : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    ∃ sys : PreGelationSystem (Fin 2),
      sys.G = rankOneKernel w ∧
      IsMonodisperseIC (sys.lam 0) ∧
      normSecondMoment sys.lam 0 = q₀ ∧
      (ENNReal.ofReal (kernelSup sys.G))⁻¹ = ENNReal.ofReal (1 / 4) ∧
      (ENNReal.ofReal (mercerAlphaMax sys.G))⁻¹ = ENNReal.ofReal (1 / 4) ∧
      ENNReal.ofReal (1 / 4) ≤ gelationTime sys.lam ∧
      gelationTime sys.lam ≤ ENNReal.ofReal (4 / 9) ∧
      ENNReal.ofReal (4 / 9) < (ENNReal.ofReal (kernelInf sys.G))⁻¹ ∧
      (ENNReal.ofReal (kernelInf sys.G))⁻¹ = 1 := by
  intro w q₀
  have hw_nn : ∀ x : Fin 2, 0 ≤ w x := fun x ↦ by fin_cases x <;> norm_num [w]
  have hw_le : ∀ x : Fin 2, w x ≤ 2 := fun x ↦ by fin_cases x <;> norm_num [w]
  have hG := rankOneKernel_isBoundedNonnegKernel hw_nn hw_le
  have hq₀ : IsProbProfile q₀ := ⟨fun x ↦ by fin_cases x <;> norm_num [q₀], by
    have hs : ∑ x : Fin 2, q₀ x = 1 := by rw [Fin.sum_univ_two]; norm_num [q₀]
    exact hs ▸ hasSum_fintype q₀⟩
  obtain ⟨sys, hsysG, _, _, hsysIC, hM2_0, hp0⟩ :=
    exists_preGelationSystem_of_probProfile hG hq₀
  obtain ⟨_, hαmax, _, hlb, hub⟩ := sys.rankOneKernel_gelation hw_nn hw_le hsysG
  have hsup_w : ⨆ x : Fin 2, w x = 2 :=
    le_antisymm (ciSup_le hw_le)
      ((by norm_num [w] : (2 : ℝ) ≤ w 1).trans (le_ciSup (Finite.bddAbove_range w) 1))
  have hksup : kernelSup sys.G = 4 := by
    rw [hsysG]
    refine le_antisymm
      (kernelSup_le fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [rankOneKernel_apply, w])
      ((by norm_num [rankOneKernel_apply, w] : (4 : ℝ) ≤ rankOneKernel w 1 1).trans
        (le_kernelSup hG 1 1))
  have hkinf : kernelInf sys.G = 1 := by
    rw [hsysG]
    refine le_antisymm
      ((kernelInf_le hG 0 0).trans_eq (by norm_num [rankOneKernel_apply, w]))
      (le_kernelInf fun x y ↦ by fin_cases x <;> fin_cases y <;> norm_num [rankOneKernel_apply, w])
  have hsum_wq : (∑' x : Fin 2, w x * normSecondMoment sys.lam 0 x) ^ 2 = 9 / 4 := by
    rw [hp0, tsum_fintype, Fin.sum_univ_two]; norm_num [w, q₀]
  have hinv4 : (ENNReal.ofReal (4 : ℝ))⁻¹ = ENNReal.ofReal (1 / 4) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4)]; norm_num
  have hinv94 : (ENNReal.ofReal (9 / 4 : ℝ))⁻¹ = ENNReal.ofReal (4 / 9) := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 9 / 4)]; norm_num
  rw [hsup_w, show (2 : ℝ) ^ 2 = 4 by norm_num] at hαmax hlb
  rw [hM2_0, ENNReal.ofReal_one, mul_one, hinv4] at hlb
  rw [hsum_wq, hM2_0, ENNReal.ofReal_one, mul_one, hinv94] at hub
  refine ⟨sys, hsysG, hsysIC, hp0, by rw [hksup, hinv4], by rw [hαmax, hinv4], hlb, hub, ?_, ?_⟩
  · rw [hkinf, ENNReal.ofReal_one, inv_one, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
  · rw [hkinf, ENNReal.ofReal_one, inv_one]

end ConstantAndRankOne

/-! ### Finite-Dimensional Feature-Map Mercer Kernels -/

section FiniteDimFeatureExample

variable {S : Type*}

/-- Finite-dimensional Euclidean feature map: for bounded $\psi : \mathcal{S} \to \mathbb{R}^d$
with $\langle \psi(x), \psi(y) \rangle \ge 0$, `innerFeatureKernel ψ` is Mercer and bounded
nonnegative, $\alpha(t) = \lVert \sum_x p_t(x) \psi(x) \rVert^2$, and
$\alpha_{\max} = \sup_x \lVert \psi(x) \rVert^2$. -/
theorem PreGelationSystem.euclideanFeatureKernel_gelation {d : ℕ}
    (sys : PreGelationSystem S) {ψ : S → EuclideanSpace ℝ (Fin d)} {C : ℝ}
    (hψ : ∀ x, ‖ψ x‖ ≤ C) (hnn : ∀ x y, 0 ≤ ⟪ψ x, ψ y⟫_ℝ)
    (hsysG : sys.G = innerFeatureKernel ψ) :
    IsMercerKernel (innerFeatureKernel ψ) ∧
      IsBoundedNonnegKernel (innerFeatureKernel ψ) (max C 0 ^ 2) ∧
      mercerAlphaMax sys.G = ⨆ x : S, ‖ψ x‖ ^ 2 ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        effectiveRate sys.G sys.lam t = ‖barycenter ψ (normSecondMoment sys.lam t)‖ ^ 2) ∧
      (ENNReal.ofReal (⨆ x : S, ‖ψ x‖ ^ 2) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal (‖barycenter ψ (normSecondMoment sys.lam 0)‖ ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  obtain ⟨hα, hlb, hub⟩ := euclideanFeatureKernel_gelationTime_bounds
    (m2 := sys.m2Fun) (M2 := sys.M2Fun) hψ hnn sys.hgel_pos
    (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht) sys.hM2_init_pos
    (fun _ ht ↦ m2_ode_of_eq sys hsysG ht) (fun _ ht ↦ M2_ode_of_eq sys hsysG ht) sys.hblowup
  simp only [← hsysG, PreGelationSystem.alphaPayoff_eq_effectiveRate,
    PreGelationSystem.normProfile_eq_normSecondMoment, PreGelationSystem.M2Fun_apply]
    at hα hlb hub
  exact ⟨innerFeatureKernel_isMercerKernel hψ, innerFeatureKernel_isBoundedNonnegKernel hψ hnn,
    hsysG ▸ mercerAlphaMax_innerFeatureKernel hψ, hα, hlb, hub⟩

/-- Norm-maximizer specialization for Euclidean feature kernels: when $\lVert \psi \rVert$ attains
its maximum at $x_{\max}$, $\alpha_{\max} = \lVert \psi(x_{\max}) \rVert^2$ and
$(\lVert \psi(x_{\max}) \rVert^2 M_2(0))^{-1} \le t_{\mathrm{gel}}$. -/
theorem PreGelationSystem.euclideanFeatureKernel_maximizer_bounds {d : ℕ}
    (sys : PreGelationSystem S) {ψ : S → EuclideanSpace ℝ (Fin d)} {x_max : S}
    (hmax : ∀ x, ‖ψ x‖ ≤ ‖ψ x_max‖) (hnn : ∀ x y, 0 ≤ ⟪ψ x, ψ y⟫_ℝ)
    (hsysG : sys.G = innerFeatureKernel ψ) :
    mercerAlphaMax sys.G = ‖ψ x_max‖ ^ 2 ∧
      (ENNReal.ofReal (‖ψ x_max‖ ^ 2) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal (‖barycenter ψ (normSecondMoment sys.lam 0)‖ ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  have : Nonempty S := ⟨x_max⟩
  obtain ⟨_, _, hαmax, _, hlb, hub⟩ := sys.euclideanFeatureKernel_gelation hmax hnn hsysG
  have hbdd : BddAbove (Set.range fun x : S ↦ ‖ψ x‖ ^ 2) :=
    ⟨‖ψ x_max‖ ^ 2, forall_mem_range.2 fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hmax x) 2⟩
  have hsup : ⨆ x : S, ‖ψ x‖ ^ 2 = ‖ψ x_max‖ ^ 2 :=
    le_antisymm (ciSup_le fun x ↦ pow_le_pow_left₀ (norm_nonneg _) (hmax x) 2)
      (le_ciSup hbdd x_max)
  rw [hsup] at hαmax hlb
  exact ⟨hαmax, hlb, hub⟩

end FiniteDimFeatureExample

/-! ### Finite Linear Combinations of Rank-One Kernels (`main.tex:708`) -/

section RankOneLinearCombination

variable {S : Type*}

/-- Finite linear combination of rank-one spatial kernels
$G(x, y) = \sum_{k=0}^{m-1} c_k \, w_k(x) \, w_k(y)$ (`main.tex` line 708). -/
def rankOneSumKernel {m : ℕ} (c : Fin m → ℝ) (w : Fin m → S → ℝ) (x y : S) : ℝ :=
  ∑ k : Fin m, c k * (w k x * w k y)

/-- Unfolding lemma for `rankOneSumKernel`. -/
theorem rankOneSumKernel_def {m : ℕ} (c : Fin m → ℝ) (w : Fin m → S → ℝ) :
    rankOneSumKernel c w = fun x y ↦ ∑ k : Fin m, c k * (w k x * w k y) := rfl

/-- Pointwise evaluation lemma for `rankOneSumKernel`. -/
@[simp]
theorem rankOneSumKernel_apply {m : ℕ} (c : Fin m → ℝ) (w : Fin m → S → ℝ) (x y : S) :
    rankOneSumKernel c w x y = ∑ k : Fin m, c k * (w k x * w k y) := rfl

private noncomputable def rankOneSumFeature {m : ℕ} (c : Fin m → ℝ) (w : Fin m → S → ℝ)
    (x : S) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun k ↦ Real.sqrt (c k) * w k x)

private lemma rankOneSumKernel_eq_innerFeatureKernel {m : ℕ} {c : Fin m → ℝ}
    (hc : ∀ k, 0 ≤ c k) (w : Fin m → S → ℝ) :
    rankOneSumKernel c w = innerFeatureKernel (rankOneSumFeature c w) := by
  ext x y
  rw [rankOneSumKernel_apply, innerFeatureKernel_apply, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [rankOneSumFeature, star_trivial]
  calc c k * (w k x * w k y)
      = (Real.sqrt (c k) * Real.sqrt (c k)) * (w k x * w k y) := by
          rw [Real.mul_self_sqrt (hc k)]
    _ = (Real.sqrt (c k) * w k y) * (Real.sqrt (c k) * w k x) := by ring

private lemma norm_rankOneSumFeature_sq {m : ℕ} {c : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k)
    (w : Fin m → S → ℝ) (x : S) :
    ‖rankOneSumFeature c w x‖ ^ 2 = ∑ k : Fin m, c k * (w k x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← innerFeatureKernel_apply,
    ← rankOneSumKernel_eq_innerFeatureKernel hc w, rankOneSumKernel_apply]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [sq]

private lemma norm_rankOneSumFeature_le {m : ℕ} {c B_w : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k)
    (w : Fin m → S → ℝ) (hw : ∀ k x, |w k x| ≤ B_w k) (x : S) :
    ‖rankOneSumFeature c w x‖ ≤ Real.sqrt (∑ k : Fin m, c k * (max (B_w k) 0) ^ 2) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_rankOneSumFeature_sq hc w x]
  refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hc k)
  calc (w k x) ^ 2 = |w k x| ^ 2 := (sq_abs _).symm
    _ ≤ (max (B_w k) 0) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        ((hw k x).trans (le_max_left _ _)) 2

private lemma kernelQuadForm_rankOneSumKernel {m : ℕ} (c : Fin m → ℝ) {w : Fin m → S → ℝ}
    {B_w : Fin m → ℝ} (hw : ∀ k x, |w k x| ≤ B_w k) {q : S → ℝ}
    (hq : Summable fun x ↦ |q x|) :
    kernelQuadForm (rankOneSumKernel c w) q =
      ∑ k : Fin m, c k * (∑' x : S, w k x * q x) ^ 2 := by
  have hM : ∀ x y : S, |rankOneSumKernel c w x y| ≤ ∑ k : Fin m, |c k| * (max (B_w k) 0) ^ 2 := by
    intro x y
    rw [rankOneSumKernel_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |w k x| * |w k y| ≤ max (B_w k) 0 * max (B_w k) 0 := mul_le_mul
          ((hw k x).trans (le_max_left _ _)) ((hw k y).trans (le_max_left _ _))
          (abs_nonneg _) (le_max_right _ _)
      _ = (max (B_w k) 0) ^ 2 := (sq _).symm
  have hsumm (k : Fin m) : Summable fun p : S × S ↦ c k * (w k p.1 * w k p.2) * q p.1 * q p.2 := by
    refine Summable.of_norm ?_
    have hbd : Summable fun p : S × S ↦ (|c k| * (max (B_w k) 0) ^ 2) * (|q p.1| * |q p.2|) :=
      (hq.mul_of_nonneg hq (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hbd
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, mul_assoc (|c k| * _)]
    have h1 : |w k p.1| * |w k p.2| ≤ (max (B_w k) 0) ^ 2 := by
      rw [sq]
      exact mul_le_mul ((hw k p.1).trans (le_max_left _ _))
        ((hw k p.2).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg (c k)))
      (mul_nonneg (abs_nonneg (q p.1)) (abs_nonneg (q p.2)))
  rw [kernelQuadForm_eq_tsum_prod hM hq]
  have hswap : (∑' p : S × S, rankOneSumKernel c w p.1 p.2 * q p.1 * q p.2) =
      ∑ k : Fin m, ∑' p : S × S, c k * (w k p.1 * w k p.2) * q p.1 * q p.2 := by
    calc (∑' p : S × S, rankOneSumKernel c w p.1 p.2 * q p.1 * q p.2)
        = ∑' p : S × S, ∑ k : Fin m, c k * (w k p.1 * w k p.2) * q p.1 * q p.2 := by
            refine tsum_congr fun p ↦ ?_
            rw [rankOneSumKernel_apply, Finset.sum_mul, Finset.sum_mul]
      _ = ∑ k : Fin m, ∑' p : S × S, c k * (w k p.1 * w k p.2) * q p.1 * q p.2 :=
            Summable.tsum_finsetSum fun k _ ↦ hsumm k
  rw [hswap]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwq : Summable fun x : S ↦ w k x * q x := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
      (hq.mul_left (max (B_w k) 0)))
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hw k x).trans (le_max_left _ _)) (abs_nonneg _)
  have hprod : Summable fun p : S × S ↦ (w k p.1 * q p.1) * (w k p.2 * q p.2) :=
    ((hwq.abs.mul_of_nonneg hwq.abs (fun _ ↦ abs_nonneg _)
        (fun _ ↦ abs_nonneg _)).of_norm_bounded_eventually
      (g := fun p : S × S ↦ |w k p.1 * q p.1| * |w k p.2 * q p.2|)
      (Eventually.of_forall fun p ↦ by rw [Real.norm_eq_abs, abs_mul]))
  calc (∑' p : S × S, c k * (w k p.1 * w k p.2) * q p.1 * q p.2)
      = ∑' p : S × S, c k * ((w k p.1 * q p.1) * (w k p.2 * q p.2)) :=
          tsum_congr fun p ↦ by ring
    _ = c k * ∑' p : S × S, (w k p.1 * q p.1) * (w k p.2 * q p.2) := hprod.tsum_mul_left (c k)
    _ = c k * (∑' x : S, w k x * q x) ^ 2 := by
          rw [← hwq.tsum_mul_tsum hwq hprod, sq]

/-- Any finite nonnegative linear combination of bounded rank-one kernels
$G(x, y) = \sum_{k=0}^{m-1} c_k w_k(x) w_k(y)$ ($c_k \ge 0$, $|w_k(x)| \le B_w(k)$) is a
Mercer kernel (`main.tex` line 708). -/
theorem rankOneSumKernel_isMercerKernel {m : ℕ} {c B_w : Fin m → ℝ}
    (hc : ∀ k, 0 ≤ c k) {w : Fin m → S → ℝ} (hw : ∀ k x, |w k x| ≤ B_w k) :
    IsMercerKernel (rankOneSumKernel c w) := by
  rw [rankOneSumKernel_eq_innerFeatureKernel hc w]
  exact innerFeatureKernel_isMercerKernel (norm_rankOneSumFeature_le hc w hw)

/-- Mercer replicator rates and sharp gelation bounds for finite nonnegative linear combinations of
rank-one kernels $G(x, y) = \sum_{k=0}^{m-1} c_k w_k(x) w_k(y)$ (`main.tex` line 708):
$\alpha(t) = \sum_{k=0}^{m-1} c_k (\sum_x w_k(x) p_t(x))^2$,
$\alpha_{\max} = \sup_x \sum_{k=0}^{m-1} c_k w_k(x)^2$, and matching sharp gelation bounds. -/
theorem PreGelationSystem.rankOneSumKernel_gelation {m : ℕ} (sys : PreGelationSystem S)
    {c B_w : Fin m → ℝ} (hc : ∀ k, 0 ≤ c k) {w : Fin m → S → ℝ} (hw : ∀ k x, |w k x| ≤ B_w k)
    (hsysG : sys.G = rankOneSumKernel c w) :
    IsMercerKernel sys.G ∧
      mercerAlphaMax sys.G = ⨆ x : S, ∑ k : Fin m, c k * (w k x) ^ 2 ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        effectiveRate sys.G sys.lam t =
          ∑ k : Fin m, c k * (∑' x : S, w k x * normSecondMoment sys.lam t x) ^ 2) ∧
      (ENNReal.ofReal (⨆ x : S, ∑ k : Fin m, c k * (w k x) ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal (∑ k : Fin m, c k * (∑' x : S, w k x * normSecondMoment sys.lam 0 x) ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  have hGm : IsMercerKernel sys.G := hsysG ▸ rankOneSumKernel_isMercerKernel hc hw
  have hαmax : mercerAlphaMax sys.G = ⨆ x : S, ∑ k : Fin m, c k * (w k x) ^ 2 := by
    rw [mercerAlphaMax_eq_iSup_diag hGm]
    refine iSup_congr fun x ↦ ?_
    rw [hsysG, rankOneSumKernel_apply]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [sq]
  have hα (t : ℝ) (ht : t ∈ preGelInterval (gelationTime sys.lam)) :
      effectiveRate sys.G sys.lam t =
        ∑ k : Fin m, c k * (∑' x : S, w k x * normSecondMoment sys.lam t x) ^ 2 := by
    have hp := sys.isProbProfile_normSecondMoment ht
    change kernelQuadForm sys.G (normSecondMoment sys.lam t) = _
    rw [hsysG, kernelQuadForm_rankOneSumKernel c hw hp.summable_abs]
  obtain ⟨_, _, _, hlb, hub⟩ := sys.replicator_mercer_gelation hGm
  rw [hαmax] at hlb
  rw [hα 0 (zero_mem_preGelInterval sys.hgel_pos)] at hub
  exact ⟨hGm, hαmax, hα, hlb, hub⟩

end RankOneLinearCombination

/-! ### Translation-Invariant Cyclic Kernels on $\mathbb{Z}/L\mathbb{Z}$ -/

section CyclicTranslationInvariantExample

/-- Translation-invariant cyclic kernel on $\mathbb{Z}/L\mathbb{Z}$: for even nonnegative
$g : \mathrm{ZMod}\, L \to \mathbb{R}$ with $\mathrm{Re}\,\hat{g}(k) \ge 0$,
$\alpha(t) = \sqrt{L} \sum_k \mathrm{Re}\,\hat{g}(k) |\widehat{p_t}(k)|^2$,
$\alpha_{\max} = g(0) = L^{-1/2} \sum_k \mathrm{Re}\,\hat{g}(k)$, and both exact and spectral-peak
gelation bounds hold. -/
theorem PreGelationSystem.cyclicKernel_gelation {L : ℕ} [NeZero L]
    (sys : PreGelationSystem (ZMod L)) {g : ZMod L → ℝ}
    (hg_nn : ∀ x, 0 ≤ g x) (heven : ∀ x, g (-x) = g x)
    (hhat_nn : ∀ k, 0 ≤ (unitaryDftFun g k).re) (hsysG : sys.G = cyclicKernel g) :
    IsMercerKernel (cyclicKernel g) ∧
      (mercerAlphaMax sys.G = g 0 ∧
        g 0 = (Real.sqrt L)⁻¹ * ∑ k : ZMod L, (unitaryDftFun g k).re) ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        effectiveRate sys.G sys.lam t =
          Real.sqrt L * ∑ k : ZMod L,
            (unitaryDftFun g k).re * ‖unitaryDftFun (normSecondMoment sys.lam t) k‖ ^ 2) ∧
      (ENNReal.ofReal (Real.sqrt L *
          Finset.univ.sup' Finset.univ_nonempty (fun k ↦ (unitaryDftFun g k).re)) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        (ENNReal.ofReal (g 0) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ∧
      (ENNReal.ofReal (g 0) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal (Real.sqrt L * ∑ k : ZMod L,
            (unitaryDftFun g k).re * ‖unitaryDftFun (normSecondMoment sys.lam 0) k‖ ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  obtain ⟨hα, _, hpeak_lb, hlb, hub⟩ :=
    cyclicKernel_gelationTime_bounds (m2 := sys.m2Fun) (M2 := sys.M2Fun)
      hg_nn heven hhat_nn sys.hgel_pos
      (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht) sys.hM2_init_pos
      (fun _ ht ↦ m2_ode_of_eq sys hsysG ht) (fun _ ht ↦ M2_ode_of_eq sys hsysG ht) sys.hblowup
  simp only [← hsysG, PreGelationSystem.alphaPayoff_eq_effectiveRate,
    PreGelationSystem.normProfile_eq_normSecondMoment, PreGelationSystem.M2Fun_apply]
    at hα hpeak_lb hlb hub
  exact ⟨cyclicKernel_isMercerKernel heven hhat_nn,
    ⟨hsysG ▸ mercerAlphaMax_cyclicKernel heven hhat_nn, g_zero_eq_sum_unitaryDft heven⟩,
    hα, hpeak_lb, hlb, hub⟩

/-- Concrete `ZMod 3` Smoluchowski trajectory for a cyclic Mercer kernel: for $g(0) = 2$,
$g(1) = g(2) = 1$ and $q_0 = (2/3, 1/6, 1/6)$, there exists a classical
`PreGelationSystem (ZMod 3)` with $\alpha_{\max} = 2$, $\alpha(0) = 3/2$, and
$1/2 \le t_{\mathrm{gel}} \le 2/3 < \infty$. -/
theorem cyclicKernel_zmodThree_smoluchowski_witness :
    let g : ZMod 3 → ℝ := fun x ↦ if x = 0 then 2 else 1
    let q₀ : ZMod 3 → ℝ := fun x ↦ if x = 0 then 2 / 3 else 1 / 6
    ∃ sys : PreGelationSystem (ZMod 3),
      sys.G = cyclicKernel g ∧
      IsMonodisperseIC (sys.lam 0) ∧
      normSecondMoment sys.lam 0 = q₀ ∧
      IsMercerKernel sys.G ∧
      mercerAlphaMax sys.G = 2 ∧
      effectiveRate sys.G sys.lam 0 = 3 / 2 ∧
      ENNReal.ofReal (1 / 2) ≤ gelationTime sys.lam ∧
      gelationTime sys.lam ≤ ENNReal.ofReal (2 / 3) ∧
      gelationTime sys.lam ≠ ⊤ := by
  intro g q₀
  have hg_nn : ∀ x : ZMod 3, 0 ≤ g x := fun x ↦ by
    fin_cases x <;> dsimp [g] <;> split_ifs <;> norm_num
  have hg_even : ∀ x : ZMod 3, g (-x) = g x := fun x ↦ by simp [g]
  have hdft : ∀ k : ZMod 3, 0 ≤ (unitaryDftFun g k).re := fun k ↦ by
    rw [unitaryDftFun_apply]
    have hre : ((Real.sqrt (3 : ℕ) : ℂ)⁻¹ *
        ∑ x : ZMod 3, ZMod.stdAddChar (-(x * k)) * (g x : ℂ)).re =
        (Real.sqrt 3)⁻¹ * (∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re * g x) := by
      have hsqrt_re : ((Real.sqrt (3 : ℕ) : ℂ)⁻¹).re = (Real.sqrt 3)⁻¹ := by
        rw [← Complex.ofReal_inv, Complex.ofReal_re]; norm_num
      have hsqrt_im : ((Real.sqrt (3 : ℕ) : ℂ)⁻¹).im = 0 := by
        rw [← Complex.ofReal_inv, Complex.ofReal_im]
      rw [Complex.mul_re, hsqrt_re, hsqrt_im, zero_mul, sub_zero, Complex.re_sum]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp [Complex.mul_re]
    rw [hre]
    refine mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 3)) ?_
    have hsum_char (k : ZMod 3) (hk : k ≠ 0) :
        ∑ x : ZMod 3, ZMod.stdAddChar (-(x * k)) = 0 := by
      have hprim : (ZMod.stdAddChar (N := 3)).IsPrimitive := ZMod.isPrimitive_stdAddChar 3
      have hfun : ∀ x : ZMod 3, -(x * k) = (-k) * x := fun x ↦ by ring
      simp_rw [hfun]
      exact AddChar.sum_eq_zero_of_ne_one (hprim (neg_ne_zero.2 hk))
    have hsum_re (k : ZMod 3) : ∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re * g x =
        1 + ∑ x : ZMod 3, (ZMod.stdAddChar (-(x * k))).re := by
      have hsplit (x : ZMod 3) : (ZMod.stdAddChar (-(x * k))).re * g x =
          (if x = 0 then (ZMod.stdAddChar (-(x * k))).re else 0) +
            (ZMod.stdAddChar (-(x * k))).re := by
        by_cases hx : x = 0 <;> simp [g, hx]; ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp [AddChar.map_zero_eq_one]
    rw [hsum_re]
    by_cases hk : k = 0
    · subst hk
      simp [AddChar.map_zero_eq_one]
      norm_num
    · have hc0 := congrArg Complex.re (hsum_char k hk)
      rw [Complex.re_sum, Complex.zero_re] at hc0
      linarith
  have hGm : IsMercerKernel (cyclicKernel g) := cyclicKernel_isMercerKernel hg_even hdft
  have hαmax_g : mercerAlphaMax (cyclicKernel g) = 2 :=
    mercerAlphaMax_cyclicKernel hg_even hdft
  have hG : IsBoundedNonnegKernel (cyclicKernel g) 2 := ⟨fun x y ↦ hg_nn (x - y), fun x y ↦ by
    rw [cyclicKernel_apply]; dsimp [g]; split_ifs <;> norm_num⟩
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 - 2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 - 1 : ZMod 3) ≠ 0 := by decide
  have hsum3 (f : ZMod 3 → ℝ) : ∑ x : ZMod 3, f x = f 0 + f 1 + f 2 := by
    have hu : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hq₀ : IsProbProfile q₀ := ⟨fun x ↦ by dsimp [q₀]; split_ifs <;> norm_num, by
    have hs : ∑ x : ZMod 3, q₀ x = 1 := by
      rw [hsum3]; simp [q₀, h10, h20]; norm_num
    exact hs ▸ hasSum_fintype q₀⟩
  obtain ⟨sys, hsysG, _, _, hsysIC, hM2_0, hp0⟩ :=
    exists_preGelationSystem_of_probProfile hG hq₀
  obtain ⟨_, _, hα_dft, _, hlb, hub⟩ :=
    sys.cyclicKernel_gelation (g := g) hg_nn hg_even hdft hsysG
  have hα0 : effectiveRate sys.G sys.lam 0 = 3 / 2 := by
    rw [effectiveRate_def, hsysG, hp0, tsum_fintype]
    simp_rw [tsum_fintype, cyclicKernel_apply]
    rw [hsum3, hsum3, hsum3, hsum3]
    simp only [g, q₀, sub_self, sub_zero, zero_sub, neg_eq_zero, h10, h20, h12, h21, ↓reduceIte]
    norm_num
  have hdft0 : Real.sqrt (3 : ℕ) * ∑ k : ZMod 3,
      (unitaryDftFun g k).re * ‖unitaryDftFun (normSecondMoment sys.lam 0) k‖ ^ 2 = 3 / 2 :=
    (hα_dft 0 (zero_mem_preGelInterval sys.hgel_pos)).symm.trans hα0
  have hg0 : g 0 = 2 := by simp [g]
  rw [hg0, hM2_0, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] at hlb
  rw [hdft0, hM2_0, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hub
  have hlb' : ENNReal.ofReal (1 / 2) ≤ gelationTime sys.lam := by simpa [one_div] using hlb
  have hub' : gelationTime sys.lam ≤ ENNReal.ofReal (2 / 3) := by norm_num at hub; exact hub
  exact ⟨sys, hsysG, hsysIC, hp0, hsysG ▸ hGm, hsysG ▸ hαmax_g, hα0, hlb', hub',
    (hub'.trans_lt ENNReal.ofReal_lt_top).ne⟩

end CyclicTranslationInvariantExample

/-! ### Reversible Markov Semigroup / Diffusion Kernels -/

section ReversibleMarkovExample

/-- General reversible Markov semigroup conjugation: for reversible $P = P_{1/2}^2$ with $\pi > 0$,
`symmMarkovKernel P π` is Mercer and bounded by $1$ with
$\alpha_{\max} = \sup_x P(x, x) \le 1$. -/
theorem PreGelationSystem.symmMarkovKernel_general_bounds {S : Type*}
    (sys : PreGelationSystem S) {P_half P : S → S → ℝ} {π : S → ℝ}
    (hπ : ∀ x, 0 < π x) (hP_nn : ∀ x y, 0 ≤ P x y) (hP_row : ∀ x, HasSum (P x) 1)
    (hrev_half : ∀ x y, π x * P_half x y = π y * P_half y x)
    (hrev : ∀ x y, π x * P x y = π y * P y x)
    (hsemi : ∀ x y, HasSum (fun z ↦ P_half x z * P_half z y) (P x y))
    (hsysG : sys.G = symmMarkovKernel P π) :
    IsMercerKernel (symmMarkovKernel P π) ∧
      IsBoundedNonnegKernel (symmMarkovKernel P π) 1 ∧
      (mercerAlphaMax sys.G = ⨆ x : S, P x x ∧ mercerAlphaMax sys.G ≤ 1) ∧
      (ENNReal.ofReal (⨆ x : S, P x x) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal (effectiveRate sys.G sys.lam 0) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  have hG1 := symmMarkovKernel_isBoundedNonnegKernel hπ hP_nn hP_row hrev_half hrev hsemi
  have hGm := symmMarkovKernel_isMercerKernel hπ hP_nn hP_row hrev_half hrev hsemi
  have hαmax : mercerAlphaMax sys.G = ⨆ x : S, P x x :=
    hsysG ▸ mercerAlphaMax_symmMarkovKernel hπ hP_nn hP_row hrev_half hrev hsemi
  obtain ⟨_, _, _, hlb, hub⟩ := sys.replicator_mercer_gelation (hsysG ▸ hGm)
  rw [hαmax] at hlb
  exact ⟨hGm, hG1, ⟨hαmax, hsysG ▸ mercerAlphaMax_le_bound hG1 zero_le_one⟩, hlb, hub⟩

/-- Finite-state eigenbasis expansion and spectral gelation bounds for symmetrized reversible
Markov semigroups: on finite nonempty $\mathcal{S}$ with reversible $P = P_{\mathrm{half}}^2$,
eigenvalues satisfy $\sigma_k \in [0, 1]$,
$\alpha(t) = \sum_k \sigma_k |\widehat{p_t}(k)|^2 \le \max_k \sigma_k$, and
$(M_2(0) \max_k \sigma_k)^{-1} \le (M_2(0) \max_x P(x, x))^{-1} \le t_{\mathrm{gel}} \le
(M_2(0) \sum_k \sigma_k |\widehat{p_0}(k)|^2)^{-1}$. -/
theorem PreGelationSystem.symmMarkovKernel_spectral_gelation {S : Type*}
    [Fintype S] [DecidableEq S] [Nonempty S]
    (sys : PreGelationSystem S) {P_half P : Matrix S S ℝ} {π : S → ℝ}
    (hP : ProbabilityTheory.IsStochasticMatrix P) (hπ : ∀ x, 0 < π x)
    (hrev_half : ProbabilityTheory.IsReversibleMeasure P_half π)
    (hrev : ProbabilityTheory.IsReversibleMeasure P π) (hsq : P = P_half * P_half)
    (hsysG : sys.G = symmMarkovKernel (fun a b ↦ P a b) π) :
    let hS := Matrix.isHermitian_iff_isSymm.2 (Matrix.isSymm_symmetrizedMarkov hrev hπ)
    (∀ k : S, 0 ≤ hS.eigenvalues k ∧ hS.eigenvalues k ≤ 1) ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        effectiveRate sys.G sys.lam t =
          ∑ k : S, hS.eigenvalues k *
            (∑ x : S, normSecondMoment sys.lam t x * hS.eigenvectorBasis k x) ^ 2 ∧
        effectiveRate sys.G sys.lam t ≤ Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues) ∧
      (ENNReal.ofReal (globalMoment sys.lam 2 0 *
          Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues))⁻¹ ≤
        (ENNReal.ofReal (globalMoment sys.lam 2 0 *
          Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x)))⁻¹ ∧
      (ENNReal.ofReal (globalMoment sys.lam 2 0 *
          Finset.univ.sup' Finset.univ_nonempty (fun x ↦ P x x)))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal (globalMoment sys.lam 2 0 * ∑ k : S, hS.eigenvalues k *
          (∑ x : S, normSecondMoment sys.lam 0 x * hS.eigenvectorBasis k x) ^ 2))⁻¹ := by
  intro hS
  obtain ⟨heig, hα, _, hlb_eig, hlb_diag, hub⟩ :=
    symmMarkovKernel_gelationTime_bounds (m2 := sys.m2Fun) (M2 := sys.M2Fun)
      hP hπ hrev_half hrev hsq sys.hgel_pos
      (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht) sys.hM2_init_pos
      (fun _ ht ↦ m2_ode_of_eq sys hsysG ht) (fun _ ht ↦ M2_ode_of_eq sys hsysG ht) sys.hblowup
  simp only [← hsysG, PreGelationSystem.alphaPayoff_eq_effectiveRate,
    PreGelationSystem.normProfile_eq_normSecondMoment, PreGelationSystem.M2Fun_apply]
    at hα hlb_eig hlb_diag hub
  refine ⟨heig, fun t ht ↦ ⟨hα t ht, ?_⟩, hlb_eig, hlb_diag, hub⟩
  rw [hα t ht]
  have hp := sys.isProbProfile_normSecondMoment ht
  have hsq_le_one :
      ∑ k : S, (∑ x : S, normSecondMoment sys.lam t x * hS.eigenvectorBasis k x) ^ 2 ≤ 1 := by
    rw [sum_eigenbasis_coeff_sq hπ hrev]
    calc ∑ x : S, (normSecondMoment sys.lam t x) ^ 2
        ≤ ∑ x : S, normSecondMoment sys.lam t x :=
          Finset.sum_le_sum fun x _ ↦ by nlinarith [hp.nonneg x, hp.le_one x]
      _ = 1 := by simpa [tsum_fintype] using hp.tsum_eq_one
  obtain ⟨k₀⟩ := ‹Nonempty S›
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues :=
    (heig k₀).1.trans (Finset.le_sup' hS.eigenvalues (Finset.mem_univ k₀))
  calc ∑ k : S, hS.eigenvalues k *
          (∑ x : S, normSecondMoment sys.lam t x * hS.eigenvectorBasis k x) ^ 2
      ≤ ∑ k : S, Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues *
          (∑ x : S, normSecondMoment sys.lam t x * hS.eigenvectorBasis k x) ^ 2 :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (Finset.le_sup' hS.eigenvalues (Finset.mem_univ k)) (sq_nonneg _)
    _ = Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues *
          ∑ k : S, (∑ x : S, normSecondMoment sys.lam t x * hS.eigenvectorBasis k x) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty hS.eigenvalues := by
        nlinarith

/-- Concrete `Fin 2` reversible Markov semigroup Smoluchowski trajectory: on the reversible
two-state chain $\pi = (1/3, 2/3)$ with $P_{1/2} = \binom{1/2\;\;1/2}{1/4\;\;3/4}$ and
$P = P_{1/2}^2$, $\alpha_{\max} = \max_x P(x, x) = 11/16 < 1$ yields a classical
`PreGelationSystem (Fin 2)` satisfying $1 < 16/11 \le t_{\mathrm{gel}} \le 8/3 < \infty$. -/
theorem symmMarkovKernel_finTwo_smoluchowski_witness :
    let P_half : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 4, 3 / 4]]
    let P : Matrix (Fin 2) (Fin 2) ℝ := P_half * P_half
    let π : Fin 2 → ℝ := ![1 / 3, 2 / 3]
    ∃ sys : PreGelationSystem (Fin 2),
      sys.G = symmMarkovKernel (fun a b ↦ P a b) π ∧
      IsMonodisperseIC (sys.lam 0) ∧
      IsMercerKernel sys.G ∧
      mercerAlphaMax sys.G = 11 / 16 ∧
      (1 : ℝ≥0∞) < ENNReal.ofReal (16 / 11) ∧
      ENNReal.ofReal (16 / 11) ≤ gelationTime sys.lam ∧
      gelationTime sys.lam ≤ ENNReal.ofReal (8 / 3) ∧
      gelationTime sys.lam ≠ ⊤ := by
  intro P_half P π
  have hπ : ∀ x : Fin 2, 0 < π x := fun x ↦ by fin_cases x <;> norm_num [π]
  have hP_stoch : ProbabilityTheory.IsStochasticMatrix P := by
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> norm_num [P, P_half, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;> norm_num [P, P_half, Matrix.mul_apply, Fin.sum_univ_two]
  have hrev_half : ProbabilityTheory.IsReversibleMeasure P_half π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [P_half, π]
  have hrev : ProbabilityTheory.IsReversibleMeasure P π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [P, P_half, π, Matrix.mul_apply, Fin.sum_univ_two]
  have hsemi : ∀ x y : Fin 2, HasSum (fun z ↦ P_half x z * P_half z y) (P x y) := fun x y ↦
    (by simp [P, Matrix.mul_apply] : ∑ z : Fin 2, P_half x z * P_half z y = P x y) ▸
      hasSum_fintype _
  have hG1 := symmMarkovKernel_isBoundedNonnegKernel hπ hP_stoch.nonneg
    (fun x ↦ hP_stoch.row_sum x ▸ hasSum_fintype _) hrev_half hrev hsemi
  have hGm := symmMarkovKernel_isMercerKernel hπ hP_stoch.nonneg
    (fun x ↦ hP_stoch.row_sum x ▸ hasSum_fintype _) hrev_half hrev hsemi
  obtain ⟨sys, hsysG, _, _, hsysIC, hM2_0, hp0⟩ :=
    exists_preGelationSystem_of_probProfile hG1 (isProbProfile_single (0 : Fin 2))
  obtain ⟨_, _, ⟨hαmax, _⟩, hlb, hub⟩ :=
    sys.symmMarkovKernel_general_bounds hπ hP_stoch.nonneg
      (fun x ↦ hP_stoch.row_sum x ▸ hasSum_fintype _) hrev_half hrev hsemi hsysG
  have hsup_diag : (⨆ x : Fin 2, P x x) = 11 / 16 :=
    le_antisymm
      (ciSup_le fun x ↦ by fin_cases x <;> norm_num [P, P_half, Matrix.mul_apply, Fin.sum_univ_two])
      ((by norm_num [P, P_half, Matrix.mul_apply, Fin.sum_univ_two] : (11 / 16 : ℝ) ≤ P 1 1).trans
        (le_ciSup (Finite.bddAbove_range fun x : Fin 2 ↦ P x x) 1))
  have hα0 : effectiveRate sys.G sys.lam 0 = 3 / 8 := by
    change kernelQuadForm sys.G (normSecondMoment sys.lam 0) = 3 / 8
    rw [hp0, kernelQuadForm_single, hsysG, symmMarkovKernel_diag (fun a b ↦ P a b) hπ 0]
    simp only [P, P_half, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rw [hsup_diag] at hαmax hlb
  rw [hM2_0, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 11 / 16)] at hlb
  rw [hα0, hM2_0, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 3 / 8)] at hub
  have hlb' : ENNReal.ofReal (16 / 11) ≤ gelationTime sys.lam := by norm_num at hlb; exact hlb
  have hub' : gelationTime sys.lam ≤ ENNReal.ofReal (8 / 3) := by norm_num at hub; exact hub
  have hgt1 : (1 : ℝ≥0∞) < ENNReal.ofReal (16 / 11) := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  exact ⟨sys, hsysG, hsysIC, hsysG ▸ hGm, hαmax, hgt1, hlb', hub',
    (hub'.trans_lt ENNReal.ofReal_lt_top).ne⟩

end ReversibleMarkovExample

/-! ### Radial Positive-Semidefinite Kernels on Metric Spaces -/

section RadialMetricExample

/-- Radial positive-semidefinite kernel on a metric space: for $G(x, y) = \kappa(d(x, y))$, the
canonical Moore--Aronszajn feature map $\Phi(x) = G(\cdot, x)$ (`aronszajnFeature hpsd`) satisfies
$\lVert \Phi(x) \rVert_{\mathcal{H}}^2 = G(x, x) = \kappa(0)$, $\alpha_{\max} = \kappa(0)$, and
$(\kappa(0) M_2(0))^{-1} \le t_{\mathrm{gel}} \le
(\lVert \mu_0 \rVert_{\mathcal{H}}^2 M_2(0))^{-1}$. -/
theorem PreGelationSystem.radialKernel_gelation {S : Type*} [MetricSpace S]
    (sys : PreGelationSystem S) {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ))
    (hnn : ∀ x y : S, 0 ≤ radialKernel κ x y) (hsysG : sys.G = radialKernel κ) :
    (∀ x y : S, radialKernel κ x y = ⟪aronszajnFeature hpsd x, aronszajnFeature hpsd y⟫_ℝ) ∧
      (∀ x : S, ‖aronszajnFeature hpsd x‖ ^ 2 = radialKernel κ x x ∧ radialKernel κ x x = κ 0) ∧
      mercerAlphaMax sys.G = κ 0 ∧
      (∀ t ∈ preGelInterval (gelationTime sys.lam),
        effectiveRate sys.G sys.lam t =
          ‖barycenter (aronszajnFeature hpsd) (normSecondMoment sys.lam t)‖ ^ 2) ∧
      (ENNReal.ofReal (κ 0) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ ≤
        gelationTime sys.lam ∧
      gelationTime sys.lam ≤
        (ENNReal.ofReal
            (‖barycenter (aronszajnFeature hpsd) (normSecondMoment sys.lam 0)‖ ^ 2) *
          ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
  have : Nonempty S := sys.nonempty
  let hpsdM : Matrix.PosSemidef (radialKernel (S := S) κ) := hpsd
  have hrep (x y : S) :
      radialKernel κ x y = ⟪aronszajnFeature hpsdM x, aronszajnFeature hpsdM y⟫_ℝ := by
    rw [inner_aronszajnFeature_fun, aronszajnFeature_apply, hpsd.symm y x]
  obtain ⟨hα, hlb, hub⟩ := radialKernel_gelationTime_bounds (m2 := sys.m2Fun) (M2 := sys.M2Fun)
    hpsd hnn sys.hgel_pos (fun _ ht ↦ sys.m2Fun_nonneg ht) (fun _ ht ↦ sys.M2Fun_hasSum ht)
    sys.hM2_init_pos (fun _ ht ↦ m2_ode_of_eq sys hsysG ht) (fun _ ht ↦ M2_ode_of_eq sys hsysG ht)
    sys.hblowup
  simp only [← hsysG, PreGelationSystem.alphaPayoff_eq_effectiveRate,
    PreGelationSystem.normProfile_eq_normSecondMoment, PreGelationSystem.M2Fun_apply]
    at hα hlb hub
  exact ⟨hrep, fun x ↦ ⟨norm_sq_aronszajnFeature hpsdM x, by simp [radialKernel_apply, dist_self]⟩,
    hsysG ▸ mercerAlphaMax_radialKernel hpsd, hα, hlb, hub⟩

/-- Dirac coincidence and strict-decay converse for radial positive-semidefinite kernels:
$p_0 = \delta_{x_0}$ gives $\mu_0 = \Phi(x_0)$ and $t_{\mathrm{gel}} = (\kappa(0) M_2(0))^{-1}$;
conversely, if $\kappa(r) < \kappa(0)$ for $r > 0$, then $\alpha(0) = \kappa(0) \iff
p_0 = \delta_{x_0}$ for some $x_0 \in \mathcal{S}$. -/
theorem PreGelationSystem.radialKernel_dirac_and_converse {S : Type*}
    [MetricSpace S] [DecidableEq S]
    (sys : PreGelationSystem S) {κ : ℝ → ℝ}
    (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ))
    (hnn : ∀ x y : S, 0 ≤ radialKernel κ x y) (hsysG : sys.G = radialKernel κ) :
    (∀ x₀ : S, normSecondMoment sys.lam 0 = Pi.single x₀ 1 →
      barycenter (aronszajnFeature hpsd) (normSecondMoment sys.lam 0) =
        aronszajnFeature hpsd x₀ ∧
      effectiveRate sys.G sys.lam 0 = κ 0 ∧
      gelationTime sys.lam =
        (ENNReal.ofReal (κ 0) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹) ∧
    ((∀ r : ℝ, 0 < r → κ r < κ 0) →
      (effectiveRate sys.G sys.lam 0 = κ 0 ↔
        ∃ x₀ : S, normSecondMoment sys.lam 0 = Pi.single x₀ 1)) := by
  obtain ⟨x_any⟩ := sys.nonempty
  let hpsdM : Matrix.PosSemidef (radialKernel (S := S) κ) := hpsd
  have hκ0 : 0 ≤ κ 0 := by simpa [radialKernel_apply, dist_self] using hnn x_any x_any
  obtain ⟨_, _, _, hα_bary, hlb, hub⟩ := sys.radialKernel_gelation hpsd hnn hsysG
  have h0_mem := zero_mem_preGelInterval sys.hgel_pos
  refine ⟨fun x₀ hp0 ↦ ?_, fun hstrict ↦ ?_⟩
  · have hbary : barycenter (aronszajnFeature hpsdM) (normSecondMoment sys.lam 0) =
        aronszajnFeature hpsdM x₀ := by
      rw [hp0, barycenter_def]
      have hite : (fun x : S ↦ (Pi.single x₀ (1 : ℝ) : S → ℝ) x • aronszajnFeature hpsdM x) =
          fun x : S ↦ if x = x₀ then aronszajnFeature hpsdM x₀ else 0 := by
        ext x; by_cases hx : x = x₀ <;> simp [hx]
      rw [hite, tsum_ite_eq]
    have hα_bary0 : effectiveRate sys.G sys.lam 0 =
        ‖barycenter (aronszajnFeature hpsdM) (normSecondMoment sys.lam 0)‖ ^ 2 := hα_bary 0 h0_mem
    have hα0 : effectiveRate sys.G sys.lam 0 = κ 0 := by
      rw [hα_bary0, hbary, norm_sq_aronszajnFeature, radialKernel_apply, dist_self]
    have hub' : gelationTime sys.lam ≤
        (ENNReal.ofReal (κ 0) * ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := by
      have hubM : gelationTime sys.lam ≤
          (ENNReal.ofReal (‖barycenter (aronszajnFeature hpsdM) (normSecondMoment sys.lam 0)‖ ^ 2) *
            ENNReal.ofReal (globalMoment sys.lam 2 0))⁻¹ := hub
      rwa [← hα_bary0, hα0] at hubM
    exact ⟨hbary, hα0, le_antisymm hub' hlb⟩
  · have heff : effectiveRate sys.G sys.lam 0 =
        kernelQuadForm (radialKernel κ) (normSecondMoment sys.lam 0) := by rw [hsysG]; rfl
    rw [heff]
    exact radialKernel_eq_diag_iff_single hpsd hκ0 hstrict
      (sys.isProbProfile_normSecondMoment h0_mem)

/-- Converse under `StrictAntiOn κ (Ici 0)`: when $\kappa$ is strictly decreasing on $[0, \infty)$,
$\langle q, G q \rangle = \kappa(0) \iff q = \delta_{x_0}$ for some $x_0 \in \mathcal{S}$. -/
theorem radialKernel_strictAntiOn_eq_diag_iff_single {S : Type*} [MetricSpace S] [DecidableEq S]
    {κ : ℝ → ℝ} (hpsd : IsPosSemidefKernel (radialKernel (S := S) κ)) (hκ0 : 0 ≤ κ 0)
    (hanti : StrictAntiOn κ (Ici 0)) {q : S → ℝ} (hq : IsProbProfile q) :
    kernelQuadForm (radialKernel κ) q = κ 0 ↔ ∃ x₀ : S, q = Pi.single x₀ 1 :=
  radialKernel_eq_diag_iff_single hpsd hκ0
    (fun _r hr ↦ hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hr.le hr) hq

/-- Concrete radial metric-space Smoluchowski witness: on the two-point integer metric space
$\{0, 1\} \subset \mathbb{Z}$ with strictly decreasing radial profile $\kappa(r) = 1 + e^{-r}$,
`radialKernel κ` is positive semidefinite and admits a classical `PreGelationSystem` with
$\alpha_{\max} = 2$ and $t_{\mathrm{gel}} = 1/2 < \infty$. -/
theorem radialKernel_twoPoint_smoluchowski_witness :
    let S₂ := ↥({0, 1} : Finset ℤ)
    let κ : ℝ → ℝ := fun r ↦ 1 + Real.exp (-r)
    ∃ sys : PreGelationSystem S₂,
      sys.G = radialKernel κ ∧
      StrictAntiOn κ (Ici 0) ∧
      IsPosSemidefKernel (radialKernel (S := S₂) κ) ∧
      IsMonodisperseIC (sys.lam 0) ∧
      mercerAlphaMax sys.G = 2 ∧
      gelationTime sys.lam = ENNReal.ofReal (1 / 2) ∧
      gelationTime sys.lam ≠ ⊤ := by
  intro S₂ κ
  let p₀ : S₂ := ⟨0, by decide⟩
  let p₁ : S₂ := ⟨1, by decide⟩
  have hp₀₁ : p₀ ≠ p₁ := by decide
  have hexh (u : S₂) : u = p₀ ∨ u = p₁ := by
    rcases u with ⟨u, hu⟩
    have hu' : u = 0 ∨ u = 1 := by simpa using hu
    rcases hu' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hκ0 : κ 0 = 2 := by dsimp [κ]; norm_num
  have hanti : StrictAntiOn κ (Ici 0) := fun _r _ _s _ hrs ↦ by
    dsimp [κ]; linarith [Real.exp_lt_exp.2 (neg_lt_neg hrs)]
  let d₀ : ℝ := dist p₀ p₁
  have hd_pos : 0 < d₀ := dist_pos.2 hp₀₁
  have hκ_lt : κ d₀ < 2 := by
    have hlt : κ d₀ < κ 0 := hanti (le_rfl : (0 : ℝ) ∈ Ici 0) hd_pos.le hd_pos
    linarith [hκ0]
  have hκ_nn : 0 ≤ κ d₀ := by dsimp [κ]; linarith [Real.exp_pos (-d₀)]
  let a : ℝ := Real.sqrt (κ d₀)
  let b : ℝ := Real.sqrt (2 - κ d₀)
  have ha2 : a * a = κ d₀ := Real.mul_self_sqrt hκ_nn
  have hb2 : b * b = 2 - κ d₀ := Real.mul_self_sqrt (by linarith)
  let Φ : S₂ → EuclideanSpace ℝ (Fin 3) := fun u ↦
    WithLp.toLp 2 ![a, if u = p₀ then b else 0, if u = p₁ then b else 0]
  have hrep (u v : S₂) : radialKernel κ u v = ⟪Φ u, Φ v⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    simp only [Φ, star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    change radialKernel κ u v = a * a +
      (if v = p₀ then b else 0) * (if u = p₀ then b else 0) +
      (if v = p₁ then b else 0) * (if u = p₁ then b else 0)
    rcases hexh u with rfl | rfl <;> rcases hexh v with rfl | rfl
    · rw [radialKernel_apply, dist_self, hκ0]; simp [hp₀₁, ha2, hb2]
    · simp [radialKernel_apply, d₀, hp₀₁, hp₀₁.symm, ha2]
    · rw [radialKernel_apply, dist_comm p₁ p₀]; simp [d₀, hp₀₁, hp₀₁.symm, ha2]
    · rw [radialKernel_apply, dist_self, hκ0]; simp [hp₀₁.symm, ha2, hb2]
  have hGm : IsMercerKernel (radialKernel (S := S₂) κ) :=
    IsMercerKernel.of_hilbert Φ (Real.sqrt 2)
      (fun u ↦ Real.le_sqrt_of_sq_le
        (by rw [← real_inner_self_eq_norm_sq, ← hrep u u, radialKernel_apply, dist_self, hκ0]))
      hrep
  have hpsd : IsPosSemidefKernel (radialKernel (S := S₂) κ) := hGm.isPosSemidefKernel
  have hnn : ∀ x y : S₂, 0 ≤ radialKernel κ x y := fun x y ↦ by
    rw [radialKernel_apply]; dsimp [κ]; linarith [Real.exp_pos (-dist x y)]
  have hG := radialKernel_isBoundedNonnegKernel hpsd hnn (by linarith : 0 ≤ κ 0)
  obtain ⟨sys, hsysG, _, _, hsysIC, hM2_0, hp0⟩ :=
    exists_preGelationSystem_of_probProfile hG (isProbProfile_single p₀)
  obtain ⟨_, _, hαmax, _, _, _⟩ := sys.radialKernel_gelation hpsd hnn hsysG
  have hgel_eq := ((sys.radialKernel_dirac_and_converse hpsd hnn hsysG).1 p₀ hp0).2.2
  rw [hκ0, hM2_0, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2)] at hgel_eq
  have hgel_half : gelationTime sys.lam = ENNReal.ofReal (1 / 2) := by
    simpa [one_div] using hgel_eq
  exact ⟨sys, hsysG, hanti, hpsd, hsysIC, hκ0 ▸ hαmax, hgel_half,
    hgel_half ▸ ENNReal.ofReal_ne_top⟩

end RadialMetricExample

end Papers.arxiv_2606_22967
