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

public import «Papers».arxiv_2603_14178.NeumannPoincare
public import «Papers».arxiv_2603_14178.DecoupledNeumann
public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Lipschitz

import PaperLib.Analysis.Sobolev.GagliardoWsp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Structural Role of Each Energy Component (Proposition 5.1)

Formalizes Proposition 5.1 (`\label{prop:ablation-structure}`) from Section 5.4 of Abbas, Azzouz,
Rahman, and Mohamed, *A fractional variational problem on a continuous-discrete time scale:
coercivity and weak solvability* (`arXiv:2603.14178v2`):

- (i) Equivalence of the reduced energy $\mathcal{E}_{\mathrm{cc}} + 2\mathcal{E}_{\mathrm{cd}}$
  (omitting $\mathcal{E}_{\mathrm{dd}}$) with the full oscillation form $\mathcal{M}(u)$.
- (ii) Two-dimensional kernel $\{(c_1, c_2, \dots, c_2)\}$ of the decoupled energy
  $\mathcal{E}_{\mathrm{cc}} + \mathcal{E}_{\mathrm{dd}}$ (omitting $\mathcal{E}_{\mathrm{cd}}$).
- (iii) Control of $L^2(\mathbb{T}, \mu)$ deviations from global constants by
  $2\mathcal{E}_{\mathrm{cd}} + \mathcal{E}_{\mathrm{dd}}$, paired with failure of coercive control
  of $\mathcal{M}(u)$ demonstrated via the high-frequency oscillation family $v_n(x) = \sin(2\pi n
  x)$.

## Main declarations

- Oscillation form and Proposition 5.1(i)–(ii): `hybridOscillationSq`, `hybridOscillationSq_def`,
  `noDD_coercivity`, `ablation_decoupled_kernel`.
- Proposition 5.1(iii) ($L^2$ control and $\mathcal{M}(u)$ counterexample):
  `noCC_controls_L2_deviation`, `sinLipschitzWith`, `sinGagliardoH`, `sinHybrid`,
  `energyCD_sinHybrid_le`, `gagliardoSeminormSq_sinGagliardoH_lower`,
  `tendsto_gagliardoSeminormSq_sinGagliardoH`, `not_noCC_coercive_oscillation`.

## Source correspondence

Section 5.4, Proposition 5.1 (`\label{prop:ablation-structure}`, lines 1007–1045) of
`arXiv:2603.14178v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal

/-! ### 1. Full oscillation quadratic form $\mathcal{M}(u)$ and ablation parts (i)–(ii) -/

/-- The oscillation and regularity form
$\mathcal{M}(u) = [v]_{H^\alpha(0, 1)}^2 + \|v - \bar v\|_{L^2(0, 1)}^2 +
\sum_{k=2}^{N+1} |a_k - \bar v|^2$ from Theorem 2.6 and Proposition 5.1. -/
def hybridOscillationSq {N : ℕ} (α : ℝ) (u : HybridSpace N α) : ℝ :=
  gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
    ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
    ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2

/-- Unfolding lemma for `hybridOscillationSq`. -/
theorem hybridOscillationSq_def {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    hybridOscillationSq α u =
      gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont +
        ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2 +
        ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2 := by rfl

/-- Proposition 5.1(i) (`\label{prop:ablation-structure}`, lines 1012–1013): the reduced energy
$\mathcal{E}_{\mathrm{cc}}(v) + 2\mathcal{E}_{\mathrm{cd}}(v, a)$ (without
$\mathcal{E}_{\mathrm{dd}}$) is equivalent to $\mathcal{M}(u)$ on $\mathcal{H}_\alpha(\mathbb{T})$.
-/
theorem noDD_coercivity {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ u : HybridSpace N α,
      C₁ * hybridOscillationSq α u ≤ energyCC α u.cont + 2 * energyCD α u ∧
        energyCC α u.cont + 2 * energyCD α u ≤ C₂ * hybridOscillationSq α u := by
  rcases interface_estimate_nodes (N := N) hα with ⟨c₁, hc₁, _, _, h_iface⟩
  rcases interface_coercivity hN hα with ⟨_, _, C₂, hC₂, h_coerc⟩
  set C₁ : ℝ := min 1 (2 * c₁)
  have hC₁_pos : 0 < C₁ := lt_min zero_lt_one (by positivity)
  refine ⟨C₁, hC₁_pos, C₂, hC₂, fun u ↦ ?_⟩
  rw [hybridOscillationSq_def]
  set semi : ℝ := gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) u.cont
  set oscC : ℝ := ‖u.cont.toLp - unitIntervalConstLp (unitIntervalMean u.cont.toLp)‖ ^ 2
  set oscD : ℝ := ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - unitIntervalMean u.cont.toLp| ^ 2
  have hsemi0 : 0 ≤ semi := gagliardoSeminormSq_nonneg α _ u.cont
  have hoscC0 : 0 ≤ oscC := sq_nonneg _
  have hoscD0 : 0 ≤ oscD := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hcd_lo := (h_iface u).1
  rw [sum_mean_decomposition u] at hcd_lo
  have hdd0 : 0 ≤ energyDD α u.disc := by
    rw [energyDD_def]
    exact Finset.sum_nonneg fun _ _ ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hcoerc_hi := (h_coerc u).2
  rw [hybridEnergy_decomposition] at hcoerc_hi
  refine ⟨?_, by linarith⟩
  have h1 : C₁ * semi ≤ semi := mul_le_of_le_one_left hsemi0 (min_le_left _ _)
  have h2 : C₁ * oscC ≤ 2 * c₁ * oscC :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hoscC0
  have h3 : 2 * c₁ * oscC ≤ 2 * c₁ * ((N : ℝ) * oscC) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hoscC0 hN1) (by positivity)
  have h4 : C₁ * oscD ≤ 2 * c₁ * oscD :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hoscD0
  rw [energyCC_def]
  linarith

/-- Proposition 5.1(ii) (`\label{prop:ablation-structure}`, lines 1014–1016): without the
interface term, the kernel of $\mathcal{E}_{\mathrm{cc}} + \mathcal{E}_{\mathrm{dd}}$ is
two-dimensional and consists of pairs of independent phase constants. -/
theorem ablation_decoupled_kernel {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    (∀ u : HybridSpace N α, decoupledEnergy α u = 0 ↔ u ∈ decoupledKernel N α) ∧
      Module.finrank ℝ (decoupledKernel N α) = 2 :=
  ⟨fun u ↦ decoupledEnergy_eq_zero_iff α u, finrank_decoupledKernel hN α⟩

/-! ### 2. $L^2$ control without $\mathcal{E}_{\mathrm{cc}}$ and high-frequency failure (iii) -/

/-- Proposition 5.1(iii), positive half (`\label{prop:ablation-structure}`, lines 1017–1018):
$2\mathcal{E}_{\mathrm{cd}}(v, a) + \mathcal{E}_{\mathrm{dd}}(a)$ controls the $L^2(\mathbb{T},
\mu)$ deviation from global constants. -/
theorem noCC_controls_L2_deviation {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) :
    ‖(u - hybridConst N α u.hybridMean).toHybridL2‖ ^ 2 ≤
      4 * hybridPoincareConst N α * (2 * energyCD α u + energyDD α u.disc) :=
  global_poincare_interface_discrete hN hα u

/-- Global Lipschitz bound for $x \mapsto \sin(2\pi n x)$. -/
theorem sinLipschitzWith (n : ℕ) :
    LipschitzWith ‖2 * Real.pi * n‖₊ (fun x : ℝ ↦ Real.sin (2 * Real.pi * n * x)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    have hnonneg : 0 ≤ 2 * Real.pi * (n : ℝ) :=
      mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) (Nat.cast_nonneg n)
    rw [Real.dist_eq, Real.dist_eq, coe_nnNorm, Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc |Real.sin (2 * Real.pi * (n : ℝ) * x) - Real.sin (2 * Real.pi * (n : ℝ) * y)|
        ≤ |2 * Real.pi * (n : ℝ) * x - 2 * Real.pi * (n : ℝ) * y| :=
          Real.abs_sin_sub_sin_le _ _
      _ = (2 * Real.pi * (n : ℝ)) * |x - y| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hnonneg]

/-- The sinusoidal profile $x \mapsto \sin(2\pi n x)$ viewed as an element of $H^\alpha(0, 1)$
for $\alpha < 1$. -/
def sinGagliardoH {α : ℝ} (hα : α < 1) (n : ℕ) : GagliardoH α (Set.Ioo (0 : ℝ) 1) :=
  GagliardoH.ofLipschitzWith hα (Metric.isBounded_Ioo 0 1) (sinLipschitzWith n)

/-- Hybrid test sequence $u_n = (\sin(2\pi n\,\cdot), 0, \dots, 0) \in \mathcal{H}_\alpha$
for Proposition 5.1(iii). -/
def sinHybrid {N : ℕ} {α : ℝ} (hα : α < 1) (n : ℕ) : HybridSpace N α :=
  ⟨sinGagliardoH hα n, 0⟩

private lemma sinHybrid_cont {N : ℕ} {α : ℝ} (hα : α < 1) (n : ℕ) :
    (sinHybrid (N := N) hα n).cont = sinGagliardoH hα n := rfl

private lemma sinHybrid_disc {N : ℕ} {α : ℝ} (hα : α < 1) (n : ℕ) :
    (sinHybrid (N := N) hα n).disc = 0 := rfl

/-- Uniform upper bound $\mathcal{E}_{\mathrm{cd}}(u_n) \le N$ for $u_n = (\sin(2\pi n\,\cdot),
0, \dots, 0)$. -/
theorem energyCD_sinHybrid_le {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (n : ℕ) :
    energyCD α (sinHybrid (N := N) hα₁ n) ≤ (N : ℝ) := by
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  rw [energyCD_def]
  calc ∑ i : Fin N, ∫ x in Set.Ioo (0 : ℝ) 1,
          |(sinHybrid (N := N) hα₁ n).disc i -
              ((sinHybrid (N := N) hα₁ n).cont.toLp : ℝ → ℝ) x| ^ 2 /
            |hybridNode i - x| ^ (1 + 2 * α)
      ≤ ∑ _i : Fin N, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiv_int : Integrable (fun x : ℝ ↦
            |(sinHybrid (N := N) hα₁ n).disc i -
                ((sinHybrid (N := N) hα₁ n).cont.toLp : ℝ → ℝ) x| ^ 2 /
              |hybridNode i - x| ^ (1 + 2 * α)) μ₀ := by
          have hk := hybridNodeNat_mem_hybridDiscreteNodes i
          refine (integrable_interface_fiber hk (sinHybrid hα₁ n) (sinHybrid hα₁ n)).congr
            (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [(sinHybrid hα₁ n).coeff_hybridNodeNat i, natCast_hybridNodeNat, ← hybridNode_def,
            ← sq, sq_abs]
        have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ)) μ₀ := integrable_const 1
        have hae_sin : ((sinHybrid (N := N) hα₁ n).cont.toLp : ℝ → ℝ) =ᵐ[μ₀]
            fun x : ℝ ↦ Real.sin (2 * Real.pi * (n : ℝ) * x) := by
          rw [sinHybrid_cont]
          exact GagliardoH.coeFn_ofLipschitzWith hα₁ (Metric.isBounded_Ioo 0 1)
            (sinLipschitzWith n)
        have hle_pt : ∀ᵐ x ∂μ₀,
            |(sinHybrid (N := N) hα₁ n).disc i -
                ((sinHybrid (N := N) hα₁ n).cont.toLp : ℝ → ℝ) x| ^ 2 /
              |hybridNode i - x| ^ (1 + 2 * α) ≤ 1 := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_sin] with x hx hsin
          rw [sinHybrid_disc, PiLp.zero_apply, hsin, zero_sub, abs_neg]
          have hnum : |Real.sin (2 * Real.pi * (n : ℝ) * x)| ^ 2 ≤ 1 := by
            have h1 := pow_le_pow_left₀ (abs_nonneg _)
              (Real.abs_sin_le_one (2 * Real.pi * (n : ℝ) * x)) 2
            linarith only [h1]
          have hgap : 1 ≤ |hybridNode i - x| :=
            one_le_abs_hybridNode_sub i (Set.Ioo_subset_Icc_self hx)
          have hrpow : 1 ≤ |hybridNode i - x| ^ (1 + 2 * α) :=
            Real.one_le_rpow hgap (by linarith)
          exact (div_le_self (sq_nonneg _) hrpow).trans hnum
        have hint_1 : (∫ _ in Set.Ioo (0 : ℝ) 1, (1 : ℝ)) = 1 := by
          rw [setIntegral_const, Measure.real, Real.volume_Ioo]
          norm_num
        exact (integral_mono_ae hdiv_int h1_int hle_pt).trans_eq hint_1
    _ = (N : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- Quantitative lower bound $[v_n]_{H^\alpha(0, 1)}^2 \ge \frac{3^{1+2\alpha}}{648} n^{2\alpha}$
for $v_n(x) = \sin(2\pi n x)$, $0 < \alpha < 1$, and $n \ge 1$. -/
theorem gagliardoSeminormSq_sinGagliardoH_lower {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) ^ (1 + 2 * α) / 648 * (n : ℝ) ^ (2 * α) ≤
      gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) (sinGagliardoH hα₁ n) := by
  let u : ℝ → ℝ := fun x ↦ Real.sin (2 * Real.pi * (n : ℝ) * x)
  have hfin : TauCeti.gagliardoEnergy 2 α (Set.Ioo (0 : ℝ) 1) u ≠ ⊤ :=
    (memWsp_of_lipschitzWith two_pos hα₁ (Metric.isBounded_Ioo 0 1)
      (sinLipschitzWith n)).gagliardoEnergy_ne_top
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let A : Fin n → Set ℝ := fun k ↦ Set.Ioo ((k : ℝ) / n) ((k : ℝ) / n + 1 / (12 * n))
  let B : Fin n → Set ℝ := fun k ↦
    Set.Ioo ((k : ℝ) / n + 1 / (6 * n)) ((k : ℝ) / n + 1 / (3 * n))
  have hA_sub : ∀ k : Fin n, A k ⊆ Set.Ioo (0 : ℝ) 1 := fun k x hx ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : ((k : ℝ) + 1) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt k.isLt)
    have h12 : 1 / (12 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (by linarith)
    refine ⟨lt_of_le_of_lt (div_nonneg hk0 hn_pos.le) hx.1, ?_⟩
    calc x < (k : ℝ) / n + 1 / (12 * n) := hx.2
      _ ≤ (k : ℝ) / n + 1 / n := add_le_add_right h12 _
      _ = ((k : ℝ) + 1) / n := (add_div _ _ _).symm
      _ ≤ 1 := hk1
  have hB_sub : ∀ k : Fin n, B k ⊆ Set.Ioo (0 : ℝ) 1 := fun k y hy ↦ by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1 : ((k : ℝ) + 1) / (n : ℝ) ≤ 1 :=
      (div_le_one hn_pos).mpr (by exact_mod_cast Nat.succ_le_of_lt k.isLt)
    have h3 : 1 / (3 * (n : ℝ)) ≤ 1 / (n : ℝ) :=
      div_le_div_of_nonneg_left zero_le_one hn_pos (by linarith)
    have hpos : 0 < (k : ℝ) / n + 1 / (6 * n) :=
      add_pos_of_nonneg_of_pos (div_nonneg hk0 hn_pos.le) (by positivity)
    refine ⟨hpos.trans hy.1, ?_⟩
    calc y < (k : ℝ) / n + 1 / (3 * n) := hy.2
      _ ≤ (k : ℝ) / n + 1 / n := add_le_add_right h3 _
      _ = ((k : ℝ) + 1) / n := (add_div _ _ _).symm
      _ ≤ 1 := hk1
  have hlt_disj : ∀ {i j : Fin n}, (i : ℕ) < (j : ℕ) → ∀ x ∈ A i, x ∉ A j := by
    intro i j hij x hxi hxj
    have hij' : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hij
    have h12 : 1 / (12 * (n : ℝ)) < 1 / (n : ℝ) :=
      div_lt_div_of_pos_left zero_lt_one hn_pos (by linarith)
    have hle : ((i : ℝ) + 1) / n ≤ (j : ℝ) / n :=
      div_le_div_of_nonneg_right hij' hn_pos.le
    have hsum : (i : ℝ) / n + 1 / (12 * n) < (j : ℝ) / n := by
      calc (i : ℝ) / n + 1 / (12 * n) < (i : ℝ) / n + 1 / n := add_lt_add_right h12 _
        _ = ((i : ℝ) + 1) / n := (add_div _ _ _).symm
        _ ≤ (j : ℝ) / n := hle
    linarith [hxi.2, hxj.1]
  have hA_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin n))) A := by
    intro i _ j _ hij
    refine Set.disjoint_left.mpr fun x hxi hxj ↦ ?_
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hlt_disj hlt x hxi hxj
    · exact hlt_disj hgt x hxj hxi
  have hA_sin : ∀ k : Fin n, ∀ {x : ℝ}, x ∈ A k → u x ≤ 1 / 2 := by
    intro k x hx
    set θ : ℝ := 2 * Real.pi * (n : ℝ) * x - (k : ℕ) * (2 * Real.pi)
    have hu_eq : u x = Real.sin θ := by
      dsimp only [u, θ]
      rw [← Real.sin_add_nat_mul_two_pi (2 * Real.pi * (n : ℝ) * x - (k : ℕ) * (2 * Real.pi)) k,
        sub_add_cancel]
    have hmul1 : 2 * Real.pi * (n : ℝ) * ((k : ℝ) / n) = (k : ℝ) * (2 * Real.pi) := by
      field_simp [hn_pos.ne']
    have hmul2 : 2 * Real.pi * (n : ℝ) * ((k : ℝ) / n + 1 / (12 * n)) =
        (k : ℝ) * (2 * Real.pi) + Real.pi / 6 := by
      field_simp [hn_pos.ne']
      ring
    have hscale_lo := mul_lt_mul_of_pos_left hx.1 (by positivity : 0 < 2 * Real.pi * (n : ℝ))
    have hscale_hi := mul_lt_mul_of_pos_left hx.2 (by positivity : 0 < 2 * Real.pi * (n : ℝ))
    rw [hmul1] at hscale_lo
    rw [hmul2] at hscale_hi
    have hθ0 : 0 < θ := sub_pos.mpr hscale_lo
    have hθ_hi : θ < Real.pi / 6 := by linarith only [hscale_hi]
    rw [hu_eq, ← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [hθ0, Real.pi_pos])
      (by linarith only [Real.pi_pos]) hθ_hi.le
  have hB_sin : ∀ k : Fin n, ∀ {y : ℝ}, y ∈ B k → 5 / 6 ≤ u y := by
    intro k y hy
    set φ : ℝ := 2 * Real.pi * (n : ℝ) * y - (k : ℕ) * (2 * Real.pi)
    have hu_eq : u y = Real.sin φ := by
      dsimp only [u, φ]
      rw [← Real.sin_add_nat_mul_two_pi (2 * Real.pi * (n : ℝ) * y - (k : ℕ) * (2 * Real.pi)) k,
        sub_add_cancel]
    have hmul1 : 2 * Real.pi * (n : ℝ) * ((k : ℝ) / n + 1 / (6 * n)) =
        (k : ℝ) * (2 * Real.pi) + Real.pi / 3 := by
      field_simp [hn_pos.ne']
      ring
    have hmul2 : 2 * Real.pi * (n : ℝ) * ((k : ℝ) / n + 1 / (3 * n)) =
        (k : ℝ) * (2 * Real.pi) + 2 * Real.pi / 3 := by
      field_simp [hn_pos.ne']
    have hscale_lo := mul_lt_mul_of_pos_left hy.1 (by positivity : 0 < 2 * Real.pi * (n : ℝ))
    have hscale_hi := mul_lt_mul_of_pos_left hy.2 (by positivity : 0 < 2 * Real.pi * (n : ℝ))
    rw [hmul1] at hscale_lo
    rw [hmul2] at hscale_hi
    have hφ_lo : Real.pi / 3 < φ := by linarith only [hscale_lo]
    have hφ_hi : φ < 2 * Real.pi / 3 := by linarith only [hscale_hi]
    have hsqrt : (5 / 6 : ℝ) ≤ Real.sqrt 3 / 2 := by
      have h53 : (5 / 3 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
      linarith
    refine hsqrt.trans ?_
    rw [hu_eq, ← Real.sin_pi_div_three]
    rcases le_or_gt φ (Real.pi / 2) with hle | hgt
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hle hφ_lo.le
    · rw [← Real.sin_pi_sub φ]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos]) (by linarith)
  let c₀ : ℝ≥0∞ := ENNReal.ofReal ((1 / 9 : ℝ) * (3 * (n : ℝ)) ^ (1 + 2 * α))
  have hpt : ∀ k : Fin n, ∀ x ∈ A k, ∀ y ∈ B k,
      c₀ ≤ ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) := by
    intro k x hx y hy
    have hsin_x := hA_sin k hx
    have hsin_y := hB_sin k hy
    have hudiff : 1 / 3 ≤ u y - u x := by linarith
    have hux_pos : 0 < |u x - u y| := by
      rw [abs_sub_comm]
      exact (by norm_num : (0 : ℝ) < 1 / 3).trans_le (hudiff.trans (le_abs_self _))
    have hnum_ge : (1 / 9 : ℝ) ≤ |u x - u y| ^ 2 := by
      have h13 : (1 / 3 : ℝ) ≤ |u x - u y| := by
        rw [abs_sub_comm]
        exact hudiff.trans (le_abs_self _)
      have hsq := pow_le_pow_left₀ (by norm_num) h13 2
      linarith only [hsq]
    have h12_6 : 1 / (12 * (n : ℝ)) < 1 / (6 * (n : ℝ)) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    have hyx_pos : 0 < y - x := by linarith [hx.2, hy.1, h12_6]
    have hxy_pos : 0 < |x - y| := by
      rw [abs_sub_comm, abs_of_pos hyx_pos]
      exact hyx_pos
    have hxy_le : |x - y| ≤ 1 / (3 * (n : ℝ)) := by
      rw [abs_sub_comm, abs_of_pos hyx_pos]
      linarith [hx.1, hy.2]
    have hden_le : |x - y| ^ (1 + 2 * α) ≤ ((3 * (n : ℝ)) ^ (1 + 2 * α))⁻¹ := by
      have h1 := Real.rpow_le_rpow hxy_pos.le hxy_le (z := 1 + 2 * α) (by linarith)
      rwa [one_div, Real.inv_rpow (by positivity)] at h1
    have hreal : (1 / 9 : ℝ) * (3 * (n : ℝ)) ^ (1 + 2 * α) ≤
        |u x - u y| ^ 2 / |x - y| ^ (1 + 2 * α) := by
      have hdiv := div_le_div₀ (by positivity) hnum_ge (Real.rpow_pos_of_pos hxy_pos _) hden_le
      rwa [div_inv_eq_mul] at hdiv
    rw [Module.finrank_self, Nat.cast_one, ← ofReal_norm (u x - u y), ← ofReal_norm (x - y),
      Real.norm_eq_abs (u x - u y), Real.norm_eq_abs (x - y),
      ENNReal.ofReal_rpow_of_pos hux_pos, ENNReal.ofReal_rpow_of_pos hxy_pos,
      ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hxy_pos _), Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsum_k : ∀ k : Fin n,
      c₀ * volume (B k) * volume (A k) ≤
        ∫⁻ x in A k, ∫⁻ y in Set.Ioo (0 : ℝ) 1,
          ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) := fun k ↦ by
    calc c₀ * volume (B k) * volume (A k)
        = ∫⁻ _ in A k, c₀ * volume (B k) ∂volume := (setLIntegral_const (A k) _).symm
      _ ≤ ∫⁻ x in A k, ∫⁻ y in B k,
            ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) := by
          refine setLIntegral_mono' measurableSet_Ioo fun x hx ↦ ?_
          rw [← setLIntegral_const (B k) c₀]
          exact setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt k x hx y hy
      _ ≤ ∫⁻ x in A k, ∫⁻ y in Set.Ioo (0 : ℝ) 1,
            ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) :=
          lintegral_mono fun _ ↦ lintegral_mono_set (hB_sub k)
  have hvolA : ∀ k : Fin n, (volume : Measure ℝ) (A k) = ENNReal.ofReal (1 / (12 * (n : ℝ))) :=
    fun k ↦ by
      dsimp only [A]
      rw [Real.volume_Ioo, add_sub_cancel_left]
  have hvolB : ∀ k : Fin n, (volume : Measure ℝ) (B k) = ENNReal.ofReal (1 / (6 * (n : ℝ))) :=
    fun k ↦ by
      dsimp only [B]
      rw [Real.volume_Ioo, show (k : ℝ) / n + 1 / (3 * n) - ((k : ℝ) / n + 1 / (6 * n)) =
        1 / (6 * (n : ℝ)) by ring]
  have hterm_eq : ∀ k : Fin n, c₀ * volume (B k) * volume (A k) =
      ENNReal.ofReal (((1 / 9 : ℝ) * (3 * (n : ℝ)) ^ (1 + 2 * α)) *
        (1 / (6 * (n : ℝ))) * (1 / (12 * (n : ℝ)))) := fun k ↦ by
    rw [hvolB k, hvolA k]
    dsimp only [c₀]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  have hsum_val : (∑ k : Fin n, c₀ * volume (B k) * volume (A k)) =
      ENNReal.ofReal ((3 : ℝ) ^ (1 + 2 * α) / 648 * (n : ℝ) ^ (2 * α)) := by
    rw [Finset.sum_congr rfl fun k _ ↦ hterm_eq k, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
    congr 1
    rw [Real.mul_rpow (by norm_num) hn_pos.le, Real.rpow_add hn_pos 1 (2 * α), Real.rpow_one]
    field_simp [hn_pos.ne']
    ring
  have h_enn : ENNReal.ofReal ((3 : ℝ) ^ (1 + 2 * α) / 648 * (n : ℝ) ^ (2 * α)) ≤
      TauCeti.gagliardoEnergy 2 α (Set.Ioo (0 : ℝ) 1) u := by
    rw [← hsum_val]
    calc ∑ k : Fin n, c₀ * volume (B k) * volume (A k)
        ≤ ∑ k : Fin n, ∫⁻ x in A k, ∫⁻ y in Set.Ioo (0 : ℝ) 1,
            ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) :=
          Finset.sum_le_sum fun k _ ↦ hsum_k k
      _ = ∫⁻ x in ⋃ k ∈ (Finset.univ : Finset (Fin n)), A k,
            ∫⁻ y in Set.Ioo (0 : ℝ) 1,
              ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) :=
          (lintegral_biUnion_finset hA_disj (fun _ _ ↦ measurableSet_Ioo) _).symm
      _ ≤ ∫⁻ x in Set.Ioo (0 : ℝ) 1, ∫⁻ y in Set.Ioo (0 : ℝ) 1,
            ‖u x - u y‖ₑ ^ (2 : ℝ) / ‖x - y‖ₑ ^ ((Module.finrank ℝ ℝ : ℝ) + 2 * α) :=
          lintegral_mono_set (Set.iUnion₂_subset fun k _ ↦ hA_sub k)
      _ = TauCeti.gagliardoEnergy 2 α (Set.Ioo (0 : ℝ) 1) u :=
          (TauCeti.gagliardoEnergy_def _ _ _ _).symm
  have htoReal := ENNReal.toReal_mono hfin h_enn
  rw [ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal.trans_eq (gagliardoSeminormSq_ofLipschitzWith hα₁
    (Metric.isBounded_Ioo 0 1) (sinLipschitzWith n)).symm

/-- Divergence $[v_n]_{H^\alpha(0, 1)}^2 \to +\infty$ as $n \to \infty$ for $0 < \alpha < 1$. -/
theorem tendsto_gagliardoSeminormSq_sinGagliardoH {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    Filter.Tendsto
      (fun n : ℕ ↦ gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) (sinGagliardoH hα₁ n))
      Filter.atTop Filter.atTop := by
  have hbase : Filter.Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ (1 + 2 * α) / 648 * (n : ℝ) ^ (2 * α))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop (by positivity)
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  exact Filter.tendsto_atTop_mono' Filter.atTop
    (Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ gagliardoSeminormSq_sinGagliardoH_lower hα₀ hα₁ hn⟩)
    hbase

/-- Proposition 5.1(iii), negative half (`\label{prop:ablation-structure}`, lines 1018–1021):
removing $\mathcal{E}_{\mathrm{cc}}$ destroys coercive control of $\mathcal{M}(u)$. -/
theorem not_noCC_coercive_oscillation {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ¬ ∃ c > 0, ∀ u : HybridSpace N α,
      c * hybridOscillationSq α u ≤ 2 * energyCD α u + energyDD α u.disc := by
  rintro ⟨c, hc, hcoerc⟩
  have htend := tendsto_gagliardoSeminormSq_sinGagliardoH hα₀ hα₁
  obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp htend (2 * (N : ℝ) / c + 1)).exists
  have hbound := hcoerc (sinHybrid (N := N) hα₁ n)
  have hdd0 : energyDD α (sinHybrid (N := N) hα₁ n).disc = 0 := by
    rw [energyDD_def]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [sinHybrid_disc, PiLp.zero_apply, PiLp.zero_apply, sub_self, abs_zero,
      zero_pow two_ne_zero, zero_div]
  have hcd_le := energyCD_sinHybrid_le (N := N) hα₀ hα₁ n
  have hosc_ge : gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) (sinGagliardoH hα₁ n) ≤
      hybridOscillationSq α (sinHybrid (N := N) hα₁ n) := by
    rw [hybridOscillationSq_def, sinHybrid_cont]
    have h1 : 0 ≤ ‖(sinGagliardoH hα₁ n).toLp -
        unitIntervalConstLp (unitIntervalMean (sinGagliardoH hα₁ n).toLp)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ∑ k ∈ hybridDiscreteNodes N,
        |(sinHybrid (N := N) hα₁ n).coeff k - unitIntervalMean (sinGagliardoH hα₁ n).toLp| ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith only [h1, h2]
  have hcmul : c * gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) (sinGagliardoH hα₁ n) ≤
      2 * (N : ℝ) := by
    calc c * gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) (sinGagliardoH hα₁ n)
        ≤ c * hybridOscillationSq α (sinHybrid (N := N) hα₁ n) :=
          mul_le_mul_of_nonneg_left hosc_ge hc.le
      _ ≤ 2 * energyCD α (sinHybrid (N := N) hα₁ n) +
            energyDD α (sinHybrid (N := N) hα₁ n).disc := hbound
      _ ≤ 2 * (N : ℝ) := by linarith only [hdd0, hcd_le]
  have hdiv : gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) (sinGagliardoH hα₁ n) ≤
      2 * (N : ℝ) / c := (le_div_iff₀ hc).mpr (by linarith only [hcmul])
  linarith only [hn, hdiv]

end Papers.arxiv_2603_14178
