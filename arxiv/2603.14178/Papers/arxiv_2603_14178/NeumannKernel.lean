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

public import «Papers».arxiv_2603_14178.Coercivity
public import PaperLib.Analysis.Sobolev.GagliardoHilbert.Invariance

/-!
# Constant Functions, Hybrid Mean, Mean-Zero Subspace, and Energy Kernel

Formalizes global constants, the global hybrid mean $\langle u \rangle_\mu$, the mean-zero
subspace $\mathcal{H}_{\alpha,0}(\mathbb{T})$, and Lemma 4.1 (`\label{lem:kernel}`) from Section 4
of Abbas, Azzouz, Rahman, and Mohamed, *A fractional variational problem on a continuous-discrete
time scale: coercivity and weak solvability* (`arXiv:2603.14178v2`).

## Main declarations

- Constants & mean: `volume_Ioo_lt_top`, `hybridConst`, `hybridConst_def`, `hybridConst_cont`,
  `hybridConst_disc`, `hybridConst_coeff`, `gagliardoConst_toLp_eq_unitIntervalConstLp`,
  `hybridConst_toHybridL2_eq`, `hybridConst_toHybridL2_ae_eq`, `hybridConst_zero`,
  `hybridConst_add`, `hybridConst_neg`, `hybridConst_sub`, `hybridConst_smul`,
  `hybridConst_injective`, `hybridBilin_hybridConst_left`, `hybridBilin_hybridConst_right`,
  `hybridEnergy_hybridConst`, `hybridBilin_sub_hybridConst_left`,
  `hybridBilin_sub_hybridConst_right`, `hybridEnergy_sub_hybridConst`, `hybridL2Mean`, `hybridMean`,
  `integrable_hybridMeasure_of_mem_Lp`, `norm_hybridConst_one_toHybridL2`,
  `abs_integral_hybridL2_le`, `hybridIntegralCLM`, `meanZeroSubspace`.
- Lemma 4.1 (kernel of energy): `energyCC_eq_zero_iff_const`, `hybridEnergy_eq_zero_iff_const`,
  `hybridEnergy_eq_zero_iff_ae_const`.

## Source correspondence

Section 4 (`\label{sec:neumann}`, `\label{lem:kernel}`, lines 608–626, 668) of `arXiv:2603.14178v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Constants, hybrid mean, and mean-zero subspace $\mathcal{H}_{\alpha,0}$ -/

/-- Lebesgue measure of $(0, 1)$ is finite. -/
theorem volume_Ioo_lt_top : (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1) < ⊤ := by
  rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top

/-- Constant function $(c, c, \dots, c) \in \mathcal{H}_\alpha(\mathbb{T})$. -/
def hybridConst (N : ℕ) (α c : ℝ) : HybridSpace N α :=
  ⟨GagliardoH.const α volume_Ioo_lt_top c, WithLp.toLp 2 (fun _ ↦ c)⟩

theorem hybridConst_def (N : ℕ) (α c : ℝ) : hybridConst N α c =
    ⟨GagliardoH.const α volume_Ioo_lt_top c, WithLp.toLp 2 (fun _ ↦ c)⟩ := by rfl

@[simp] theorem hybridConst_cont (N : ℕ) (α c : ℝ) :
    (hybridConst N α c).cont = GagliardoH.const α volume_Ioo_lt_top c := by rfl

@[simp] theorem hybridConst_disc (N : ℕ) (α c : ℝ) :
    (hybridConst N α c).disc = WithLp.toLp 2 (fun _ ↦ c) := by rfl

@[simp] theorem hybridConst_coeff {N : ℕ} {α : ℝ} (c : ℝ) {k : ℕ}
    (hk : k ∈ hybridDiscreteNodes N) : (hybridConst N α c).coeff k = c := by
  rw [HybridSpace.coeff_def, dite_eq_left hk]; rfl

theorem gagliardoConst_toLp_eq_unitIntervalConstLp (α c : ℝ) :
    (GagliardoH.const α volume_Ioo_lt_top c).toLp = unitIntervalConstLp c :=
  Lp.ext ((GagliardoH.coeFn_const α volume_Ioo_lt_top c).trans (unitIntervalConstLp_coeFn c).symm)

theorem hybridConst_toHybridL2_eq (N : ℕ) (α c : ℝ) :
    (hybridConst N α c).toHybridL2 = (hybridL2Equiv N).symm
      (WithLp.toLp 2 (unitIntervalConstLp c, WithLp.toLp 2 (fun _ ↦ c))) := by
  rw [HybridSpace.toHybridL2_def, hybridConst_cont, hybridConst_disc,
    gagliardoConst_toLp_eq_unitIntervalConstLp]

theorem hybridConst_toHybridL2_ae_eq (N : ℕ) (α c : ℝ) :
    ((hybridConst N α c).toHybridL2 : ℝ → ℝ) =ᵐ[hybridMeasure N] fun _ ↦ c := by
  rw [ae_eq_hybridMeasure_iff]
  refine ⟨(HybridSpace.toHybridL2_ae_eq_restrict_Ioo _).trans
    (GagliardoH.coeFn_const α volume_Ioo_lt_top c), fun i ↦ ?_⟩
  rw [HybridSpace.toHybridL2_hybridNode, hybridConst_disc, WithLp.ofLp_toLp]

private lemma gagliardoConst_eq_of_ae {α c : ℝ} {v : GagliardoH α (Set.Ioo (0 : ℝ) 1)}
    (hv : (v.toLp : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ c) :
    GagliardoH.const α volume_Ioo_lt_top c = v :=
  GagliardoH.toLp_injective (Lp.ext ((GagliardoH.coeFn_const α volume_Ioo_lt_top c).trans hv.symm))

private lemma hybridConst_eq_of_ae {N : ℕ} {α c : ℝ} {u : HybridSpace N α}
    (hc : (u.cont.toLp : ℝ → ℝ) =ᵐ[(volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)]
      fun _ ↦ c) (hd : u.disc = WithLp.toLp 2 (fun _ ↦ c)) : hybridConst N α c = u :=
  HybridSpace.ext (by rw [hybridConst_cont]; exact gagliardoConst_eq_of_ae hc) hd.symm

@[simp] theorem hybridConst_zero (N : ℕ) (α : ℝ) : hybridConst N α 0 = 0 :=
  hybridConst_eq_of_ae
    (by rw [HybridSpace.zero_cont, GagliardoH.toLp_zero]; exact Lp.coeFn_zero ℝ 2 _) rfl

theorem hybridConst_add (N : ℕ) (α c₁ c₂ : ℝ) :
    hybridConst N α (c₁ + c₂) = hybridConst N α c₁ + hybridConst N α c₂ := by
  refine hybridConst_eq_of_ae ?_ rfl
  rw [HybridSpace.add_cont, GagliardoH.toLp_add, hybridConst_cont, hybridConst_cont,
    gagliardoConst_toLp_eq_unitIntervalConstLp, gagliardoConst_toLp_eq_unitIntervalConstLp]
  filter_upwards [Lp.coeFn_add (unitIntervalConstLp c₁) (unitIntervalConstLp c₂),
    unitIntervalConstLp_coeFn c₁, unitIntervalConstLp_coeFn c₂] with x ha h1 h2
  rw [ha, Pi.add_apply, h1, h2]

theorem hybridConst_neg (N : ℕ) (α c : ℝ) : hybridConst N α (-c) = -hybridConst N α c := by
  refine hybridConst_eq_of_ae ?_ rfl
  rw [HybridSpace.neg_cont, GagliardoH.toLp_neg, hybridConst_cont,
    gagliardoConst_toLp_eq_unitIntervalConstLp]
  filter_upwards [Lp.coeFn_neg (unitIntervalConstLp c), unitIntervalConstLp_coeFn c] with x hn hc
  rw [hn, Pi.neg_apply, hc]

theorem hybridConst_sub (N : ℕ) (α c₁ c₂ : ℝ) :
    hybridConst N α (c₁ - c₂) = hybridConst N α c₁ - hybridConst N α c₂ := by
  rw [sub_eq_add_neg, hybridConst_add, hybridConst_neg, ← sub_eq_add_neg]

theorem hybridConst_smul (N : ℕ) (α r c : ℝ) :
    hybridConst N α (r * c) = r • hybridConst N α c := by
  refine hybridConst_eq_of_ae ?_ rfl
  rw [HybridSpace.smul_cont, GagliardoH.toLp_smul, hybridConst_cont,
    gagliardoConst_toLp_eq_unitIntervalConstLp]
  filter_upwards [Lp.coeFn_smul r (unitIntervalConstLp c),
    unitIntervalConstLp_coeFn c] with x hs hc
  rw [hs, Pi.smul_apply, smul_eq_mul, hc]

theorem hybridConst_injective (N : ℕ) (α : ℝ) : Function.Injective (hybridConst N α) := by
  intro c₁ c₂ h; simpa only [hybridConst_cont, gagliardoConst_toLp_eq_unitIntervalConstLp,
    unitIntervalMean_constLp] using
    congrArg (fun u : HybridSpace N α ↦ unitIntervalMean u.cont.toLp) h

@[simp] theorem hybridBilin_hybridConst_left (N : ℕ) (α c : ℝ) (φ : HybridSpace N α) :
    hybridBilin α (hybridConst N α c) φ = 0 := by
  rw [hybridBilin_def]; have hae := hybridConst_toHybridL2_ae_eq N α c
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := hybridMeasure N)).ae hae,
    (Measure.quasiMeasurePreserving_snd (μ := hybridMeasure N)).ae hae] with p h1 h2
  rw [h1, h2, sub_self, zero_mul, mul_zero]

@[simp] theorem hybridBilin_hybridConst_right (N : ℕ) (α : ℝ) (u : HybridSpace N α) (c : ℝ) :
    hybridBilin α u (hybridConst N α c) = 0 := by
  rw [hybridBilin_comm, hybridBilin_hybridConst_left]

@[simp] theorem hybridEnergy_hybridConst (N : ℕ) (α c : ℝ) :
    hybridEnergy α (hybridConst N α c) = 0 := by
  rw [← hybridBilin_self, hybridBilin_hybridConst_left]

@[simp] theorem hybridBilin_sub_hybridConst_left (N : ℕ) (α c : ℝ) (u φ : HybridSpace N α) :
    hybridBilin α (u - hybridConst N α c) φ = hybridBilin α u φ := by
  rw [sub_eq_add_neg, ← hybridConst_neg, hybridBilin_add_left, hybridBilin_hybridConst_left,
    add_zero]

@[simp] theorem hybridBilin_sub_hybridConst_right (N : ℕ) (α c : ℝ) (u φ : HybridSpace N α) :
    hybridBilin α u (φ - hybridConst N α c) = hybridBilin α u φ := by
  rw [hybridBilin_comm, hybridBilin_sub_hybridConst_left, hybridBilin_comm]

@[simp] theorem hybridEnergy_sub_hybridConst (N : ℕ) (α c : ℝ) (u : HybridSpace N α) :
    hybridEnergy α (u - hybridConst N α c) = hybridEnergy α u := by
  rw [← hybridBilin_self, hybridBilin_sub_hybridConst_left, hybridBilin_sub_hybridConst_right,
    hybridBilin_self]

/-- Global hybrid mean $\langle f \rangle_\mu := \frac{1}{N+1} \int_{\mathbb{T}} f\,d\mu$. -/
def hybridL2Mean {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N

theorem hybridL2Mean_def {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) : hybridL2Mean f =
    ((N : ℝ) + 1)⁻¹ * ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N := by rfl

/-- Global hybrid mean $\langle u \rangle_\mu := \frac{1}{N+1} \int_{\mathbb{T}} u\,d\mu$. -/
def hybridMean {N : ℕ} {α : ℝ} (u : HybridSpace N α) : ℝ :=
  ((N : ℝ) + 1)⁻¹ * ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N

/-- Dot-notation alias for `hybridMean`. -/
abbrev HybridSpace.hybridMean {N : ℕ} {α : ℝ} (u : HybridSpace N α) : ℝ :=
  Papers.arxiv_2603_14178.hybridMean u

theorem hybridMean_def {N : ℕ} {α : ℝ} (u : HybridSpace N α) : u.hybridMean =
    ((N : ℝ) + 1)⁻¹ * ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by rfl

theorem hybridMean_eq_integral_div {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u.hybridMean = (∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) / ((N : ℝ) + 1) := by
  rw [hybridMean_def, div_eq_inv_mul]

theorem integrable_hybridMeasure_of_mem_Lp {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) :
    Integrable (f : ℝ → ℝ) (hybridMeasure N) := (Lp.memLp f).integrable one_le_two

private lemma integral_hybridL2_eq_inner_const_one {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) :
    ∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N = ⟪(hybridConst N 0 1).toHybridL2, f⟫_ℝ := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hybridConst_toHybridL2_ae_eq N 0 1] with x hx
  rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_one]

theorem norm_hybridConst_one_toHybridL2 (N : ℕ) (α : ℝ) :
    ‖(hybridConst N α 1).toHybridL2‖ = Real.sqrt ((N : ℝ) + 1) := by
  have hint : (fun x : ℝ ↦
        ⟪(unitIntervalConstLp 1 : ℝ → ℝ) x, (unitIntervalConstLp 1 : ℝ → ℝ) x⟫_ℝ) =ᵐ[
      (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [unitIntervalConstLp_coeFn 1] with x hx
    rw [hx, RCLike.inner_apply, RCLike.conj_to_real, mul_one]
  rw [← Real.sqrt_sq (norm_nonneg _), HybridSpace.norm_sq_toHybridL2, hybridConst_cont,
    hybridConst_disc, gagliardoConst_toLp_eq_unitIntervalConstLp, ← real_inner_self_eq_norm_sq,
    L2.inner_def, integral_congr_ae hint, setIntegral_const, Measure.real, Real.volume_Ioo]
  congr 1; simp only [sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul, sq_abs,
    one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]; ring

/-- Cauchy--Schwarz bound $\left|\int_{\mathbb{T}} f\,d\mu\right| \le \sqrt{N + 1}\,\|f\|_{L^2}$
(line 668). -/
theorem abs_integral_hybridL2_le {N : ℕ} (f : Lp ℝ 2 (hybridMeasure N)) :
    |∫ x, (f : ℝ → ℝ) x ∂hybridMeasure N| ≤ Real.sqrt ((N : ℝ) + 1) * ‖f‖ := by
  rw [integral_hybridL2_eq_inner_const_one, ← norm_hybridConst_one_toHybridL2 N 0]
  exact abs_real_inner_le_norm _ _

private lemma integral_toHybridL2_eq_unitIntervalMean_add_sum {N : ℕ} {α : ℝ}
    (u : HybridSpace N α) : ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N =
      unitIntervalMean u.cont.toLp + ∑ k ∈ hybridDiscreteNodes N, u.coeff k := by
  rw [integral_hybridMeasure (integrable_hybridMeasure_iff.mp
    (integrable_hybridMeasure_of_mem_Lp _)), unitIntervalMean_def]
  exact congrArg₂ (· + ·) (integral_congr_ae u.toHybridL2_ae_eq_restrict_Ioo)
    (Finset.sum_congr rfl fun k hk ↦ u.toHybridL2_natCast_of_mem hk)

theorem hybridMean_eq_unitIntervalMean_add_sum {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u.hybridMean = ((N : ℝ) + 1)⁻¹ *
      (unitIntervalMean u.cont.toLp + ∑ k ∈ hybridDiscreteNodes N, u.coeff k) := by
  rw [hybridMean_def, integral_toHybridL2_eq_unitIntervalMean_add_sum]

@[simp] theorem hybridMean_hybridConst (N : ℕ) (α c : ℝ) : (hybridConst N α c).hybridMean = c := by
  rw [hybridMean_eq_unitIntervalMean_add_sum, hybridConst_cont,
    gagliardoConst_toLp_eq_unitIntervalConstLp, unitIntervalMean_constLp,
    Finset.sum_congr rfl fun k hk ↦ hybridConst_coeff c hk, Finset.sum_const,
    card_hybridDiscreteNodes, nsmul_eq_mul]
  rw [show c + (N : ℝ) * c = ((N : ℝ) + 1) * c by ring,
    inv_mul_cancel_left₀ (Nat.cast_add_one_pos N : (0 : ℝ) < _).ne']

@[simp] theorem hybridMean_sub_hybridConst_self {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    (u - hybridConst N α u.hybridMean).hybridMean = 0 := by
  have hm := hybridMean_hybridConst N α u.hybridMean; rw [hybridMean_def] at hm ⊢
  rw [(integral_congr_ae (by rw [HybridSpace.toHybridL2_sub]; exact Lp.coeFn_sub _ _)).trans
    (integral_sub (integrable_hybridMeasure_of_mem_Lp _) (integrable_hybridMeasure_of_mem_Lp _)),
    mul_sub, hm, ← hybridMean_def, sub_self]

private lemma toHybridL2_norm_le_norm {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    ‖u.toHybridL2‖ ≤ ‖u‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by rw [u.norm_sq_eq]; linarith only [hybridEnergy_nonneg α u])

/-- Continuous linear functional $u \mapsto \int_{\mathbb{T}} u\,d\mu$ on $\mathcal{H}_\alpha$. -/
def hybridIntegralCLM (N : ℕ) (α : ℝ) : StrongDual ℝ (HybridSpace N α) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N
      map_add' := fun u w ↦ by
        refine (integral_congr_ae ?_).trans (integral_add (integrable_hybridMeasure_of_mem_Lp _)
          (integrable_hybridMeasure_of_mem_Lp _))
        rw [HybridSpace.toHybridL2_add]
        exact Lp.coeFn_add _ _
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_; rw [HybridSpace.toHybridL2_smul]
        filter_upwards [Lp.coeFn_smul c u.toHybridL2] with x hx; rw [hx, Pi.smul_apply,
          smul_eq_mul] }
    (Real.sqrt ((N : ℝ) + 1)) fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      exact (abs_integral_hybridL2_le u.toHybridL2).trans
        (mul_le_mul_of_nonneg_left (toHybridL2_norm_le_norm u) (Real.sqrt_nonneg _))

@[simp] theorem hybridIntegralCLM_apply (N : ℕ) (α : ℝ) (u : HybridSpace N α) :
    hybridIntegralCLM N α u = ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N := by
  unfold hybridIntegralCLM
  exact LinearMap.mkContinuous_apply _ _ _ u

/-- Mean-zero subspace $\mathcal{H}_{\alpha,0}(\mathbb{T}) =
\{u \in \mathcal{H}_\alpha(\mathbb{T}) : \int_{\mathbb{T}} u\,d\mu = 0\}$ (line 621). -/
def meanZeroSubspace (N : ℕ) (α : ℝ) : Submodule ℝ (HybridSpace N α) :=
  LinearMap.ker (hybridIntegralCLM N α).toLinearMap

@[simp] theorem mem_meanZeroSubspace_iff {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u ∈ meanZeroSubspace N α ↔ ∫ x, (u.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N = 0 := by
  simp only [meanZeroSubspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    hybridIntegralCLM_apply]

theorem mem_meanZeroSubspace_iff_hybridMean {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u ∈ meanZeroSubspace N α ↔ u.hybridMean = 0 := by
  simp only [mem_meanZeroSubspace_iff, hybridMean_def, mul_eq_zero, inv_eq_zero]
  exact (or_iff_right (Nat.cast_add_one_pos N : (0 : ℝ) < _).ne').symm

theorem mem_meanZeroSubspace_iff_phases {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u ∈ meanZeroSubspace N α ↔
      unitIntervalMean u.cont.toLp + ∑ k ∈ hybridDiscreteNodes N, u.coeff k = 0 := by
  rw [mem_meanZeroSubspace_iff, integral_toHybridL2_eq_unitIntervalMean_add_sum]

theorem sub_hybridConst_mean_mem_meanZeroSubspace {N : ℕ} {α : ℝ} (u : HybridSpace N α) :
    u - hybridConst N α u.hybridMean ∈ meanZeroSubspace N α :=
  (mem_meanZeroSubspace_iff_hybridMean _).mpr (hybridMean_sub_hybridConst_self u)

theorem hybridConst_mem_meanZeroSubspace_iff {N : ℕ} {α c : ℝ} :
    hybridConst N α c ∈ meanZeroSubspace N α ↔ c = 0 := by
  rw [mem_meanZeroSubspace_iff_hybridMean, hybridMean_hybridConst]

/-! ### 2. Kernel of the energy (Lemma 4.1) -/

/-- $v \in H^\alpha(0, 1)$ has zero Gagliardo seminorm iff $v$ is constant on $(0, 1)$. -/
theorem energyCC_eq_zero_iff_const {α : ℝ} (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) :
    energyCC α v = 0 ↔ ∃ c : ℝ, v = GagliardoH.const α volume_Ioo_lt_top c := by
  refine ⟨fun hv ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; rw [energyCC_def, gagliardoSeminormSq_const]⟩
  rw [energyCC_def, gagliardoSeminormSq_eq_norm_diffLp_sq] at hv
  have hdiff0 : GagliardoH.diffLp v = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hv)
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hae_gpm : ∀ᵐ z ∂gagliardoProdMeasure α (Set.Ioo (0 : ℝ) 1),
      (v.toLp : ℝ → ℝ) z.1 - (v.toLp : ℝ → ℝ) z.2 = 0 := by
    filter_upwards [GagliardoH.coeFn_diffLp v, Lp.coeFn_zero ℝ 2 _] with z h1 h2
    rw [← h1, hdiff0, h2, Pi.zero_apply]
  rw [gagliardoProdMeasure_def, ae_withDensity_iff (measurable_gagliardoWeight α)] at hae_gpm
  have hae_prod : ∀ᵐ z ∂(μ₀.prod μ₀), (v.toLp : ℝ → ℝ) z.1 = (v.toLp : ℝ → ℝ) z.2 := by
    filter_upwards [hae_gpm] with z hz; by_cases h12 : z.1 = z.2
    · rw [h12]
    · exact sub_eq_zero.mp (hz (by rw [gagliardoWeight_def]; exact (ENNReal.ofReal_pos.mpr
        (Real.rpow_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h12)) _)).ne'))
  have : (ae μ₀).NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have h0 : (∅ : Set ℝ) ∈ ae μ₀ := hbot ▸ Filter.mem_bot
    rw [mem_ae_iff, Set.compl_empty] at h0; dsimp only [μ₀] at h0
    rw [Measure.restrict_apply_univ, Real.volume_Ioo] at h0; norm_num at h0
  obtain ⟨x₀, hx₀⟩ := (Measure.ae_ae_of_ae_prod hae_prod).exists
  exact ⟨(v.toLp : ℝ → ℝ) x₀, (gagliardoConst_eq_of_ae (hx₀.mono fun _ h ↦ h.symm)).symm⟩

/-- Lemma 4.1 (`\label{lem:kernel}`, lines 624–626): $\mathcal{E}_\alpha(u) = 0$ iff $u$ is a
global constant $(c, c, \dots, c)$. -/
theorem hybridEnergy_eq_zero_iff_const {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) : hybridEnergy α u = 0 ↔ ∃ c : ℝ, u = hybridConst N α c := by
  refine ⟨fun hu ↦ ?_, fun ⟨c, hc⟩ ↦ by subst hc; exact hybridEnergy_hybridConst N α c⟩
  have hpoinc := hybrid_poincare_explicit hN hα u; rw [hu, mul_zero] at hpoinc
  set c : ℝ := unitIntervalMean u.cont.toLp
  have hnn := Finset.sum_nonneg (s := hybridDiscreteNodes N) fun k _ ↦ sq_nonneg |u.coeff k - c|
  have hc0 : ‖u.cont.toLp - unitIntervalConstLp c‖ ^ 2 = 0 :=
    by linarith only [hpoinc, hnn, sq_nonneg ‖u.cont.toLp - unitIntervalConstLp c‖]
  have hd0 : ∑ k ∈ hybridDiscreteNodes N, |u.coeff k - c| ^ 2 = 0 :=
    by linarith only [hpoinc, hnn, sq_nonneg ‖u.cont.toLp - unitIntervalConstLp c‖]
  refine ⟨c, HybridSpace.ext (GagliardoH.toLp_injective (by
    rw [hybridConst_cont, gagliardoConst_toLp_eq_unitIntervalConstLp]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)))) (by
    ext i; have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hd0 _
      (hybridNodeNat_mem_hybridDiscreteNodes i)
    rw [← u.coeff_hybridNodeNat i, sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hterm)),
      hybridConst_disc, WithLp.ofLp_toLp])⟩

/-- Lemma 4.1 (`\label{lem:kernel}`, $\mu$-a.e. formulation): $\mathcal{E}_\alpha(u) = 0$ iff
$u$ is constant $\mu$-almost everywhere on $\mathbb{T}$. -/
theorem hybridEnergy_eq_zero_iff_ae_const {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (u : HybridSpace N α) :
    hybridEnergy α u = 0 ↔ ∃ c : ℝ, (u.toHybridL2 : ℝ → ℝ) =ᵐ[hybridMeasure N] fun _ ↦ c := by
  constructor
  · intro hu; rcases (hybridEnergy_eq_zero_iff_const hN hα u).mp hu with ⟨c, rfl⟩
    exact ⟨c, hybridConst_toHybridL2_ae_eq N α c⟩
  · rintro ⟨c, hc⟩; rw [hybridEnergy_def]
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := hybridMeasure N)).ae hc,
      (Measure.quasiMeasurePreserving_snd (μ := hybridMeasure N)).ae hc] with p h1 h2
    rw [h1, h2, sub_self, abs_zero, zero_pow two_ne_zero, mul_zero]

end Papers.arxiv_2603_14178
