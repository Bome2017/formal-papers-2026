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

public import «Papers».arxiv_2603_14178.NeumannKernel
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram

/-!
# Decoupled Neumann Problem and Two-Condition Solvability (Remark 4.5, Proposition 5.1(ii))

Formalizes the decoupled energy $\widetilde{\mathcal{E}}_\alpha = \mathcal{E}_{\mathrm{cc}} +
\mathcal{E}_{\mathrm{dd}}$, its two-dimensional kernel $\{(c_1, c_2, \dots, c_2) :
c_1, c_2 \in \mathbb{R}\}$, and the decoupled two-condition Neumann solvability characterization
from Remark 4.5 (`\label{rem:two-conditions}`) and Proposition 5.1(ii)
(`\label{prop:ablation-structure}`) of Abbas, Azzouz, Rahman, and Mohamed, *A fractional
variational problem on a continuous-discrete time scale: coercivity and weak solvability*
(`arXiv:2603.14178v2`).

## Main declarations

- Decoupled energy and bilinear form: `decoupledEnergy`, `decoupledEnergy_def`,
  `decoupledEnergy_nonneg`, `decoupledBilin`, `decoupledBilin_def`, `decoupledBilin_self`,
  `decoupledBilin_comm`, `decoupledBilin_add_left`, `decoupledBilin_smul_left`.
- Two-dimensional kernel (Remark 4.5, Proposition 5.1(ii)): `decoupledKernelParamMap`,
  `decoupledKernelParamMap_cont`, `decoupledKernelParamMap_disc`, `decoupledKernelParamMap_coeff`,
  `decoupledKernel`, `decoupledKernelParamMap_injective`, `finrank_decoupledKernel`,
  `decoupledEnergy_eq_zero_iff`.
- Decoupled Neumann solvability (Remark 4.5): `IsDecoupledNeumannWeakSolution`,
  `isDecoupledNeumannWeakSolution_iff`, `decoupledNeumann_exists_iff`.

## Source correspondence

Section 4, Remark 4.5 (`\label{rem:two-conditions}`, lines 719–725) and Section 5.4,
Proposition 5.1(ii) (`\label{prop:ablation-structure}`, lines 1014–1016) of `arXiv:2603.14178v2`.
-/

public section

noncomputable section

namespace Papers.arxiv_2603_14178

open MeasureTheory
open scoped InnerProductSpace

/-! ### 1. Decoupled energy $\widetilde{\mathcal{E}}_\alpha$ and bilinear form -/

/-- Decoupled energy $\widetilde{\mathcal{E}}_\alpha(u) = \mathcal{E}_{\mathrm{cc}}(v) +
\mathcal{E}_{\mathrm{dd}}(a)$ obtained by removing the interface term (`\label{rem:two-conditions}`,
line 720). -/
def decoupledEnergy {N : ℕ} (α : ℝ) (u : HybridSpace N α) : ℝ :=
  energyCC α u.cont + energyDD α u.disc

/-- Unfolding lemma for `decoupledEnergy`. -/
theorem decoupledEnergy_def {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    decoupledEnergy α u = energyCC α u.cont + energyDD α u.disc := by rfl

/-- Nonnegativity of the decoupled energy $\widetilde{\mathcal{E}}_\alpha(u)$. -/
theorem decoupledEnergy_nonneg {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    0 ≤ decoupledEnergy α u := by
  rw [decoupledEnergy_def, energyCC_def, energyDD_def]
  exact add_nonneg (gagliardoSeminormSq_nonneg α _ u.cont)
    (Finset.sum_nonneg fun _ _ ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _))

/-- Decoupled symmetric bilinear form associated with $\widetilde{\mathcal{E}}_\alpha$. -/
def decoupledBilin {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) : ℝ :=
  bilinCC α u.cont φ.cont + bilinDD α u.disc φ.disc

/-- Unfolding lemma for `decoupledBilin`. -/
theorem decoupledBilin_def {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    decoupledBilin α u φ = bilinCC α u.cont φ.cont + bilinDD α u.disc φ.disc := by rfl

/-- Diagonal evaluation of `decoupledBilin` recovers `decoupledEnergy`. -/
theorem decoupledBilin_self {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    decoupledBilin α u u = decoupledEnergy α u := by
  rw [decoupledBilin_def, decoupledEnergy_def, bilinCC_def, gagliardoBilin_self,
    ← energyCC_def, bilinDD_def, energyDD_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [sq_abs, sq]

/-- Symmetry of `decoupledBilin`. -/
theorem decoupledBilin_comm {N : ℕ} (α : ℝ) (u φ : HybridSpace N α) :
    decoupledBilin α u φ = decoupledBilin α φ u := by
  rw [decoupledBilin_def, decoupledBilin_def, bilinCC_def, bilinCC_def, gagliardoBilin_comm,
    bilinDD_def, bilinDD_def]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [mul_comm]

/-- Left additivity of `decoupledBilin`. -/
theorem decoupledBilin_add_left {N : ℕ} (α : ℝ) (u₁ u₂ φ : HybridSpace N α) :
    decoupledBilin α (u₁ + u₂) φ = decoupledBilin α u₁ φ + decoupledBilin α u₂ φ := by
  rw [decoupledBilin_def, decoupledBilin_def, decoupledBilin_def, HybridSpace.add_cont,
    HybridSpace.add_disc, bilinCC_def, bilinCC_def, bilinCC_def, gagliardoBilin_add_left,
    bilinDD_def, bilinDD_def, bilinDD_def]
  have hdd :
      (∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        ((u₁.disc + u₂.disc) p.1 - (u₁.disc + u₂.disc) p.2) * (φ.disc p.1 - φ.disc p.2) /
          |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)) =
      (∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        (u₁.disc p.1 - u₁.disc p.2) * (φ.disc p.1 - φ.disc p.2) /
          |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)) +
      ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        (u₂.disc p.1 - u₂.disc p.2) * (φ.disc p.1 - φ.disc p.2) /
          |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [PiLp.add_apply]
    ring
  rw [hdd]
  ring

/-- Left scalar homogeneity of `decoupledBilin`. -/
theorem decoupledBilin_smul_left {N : ℕ} (α : ℝ) (c : ℝ) (u φ : HybridSpace N α) :
    decoupledBilin α (c • u) φ = c * decoupledBilin α u φ := by
  rw [decoupledBilin_def, decoupledBilin_def, HybridSpace.smul_cont, HybridSpace.smul_disc,
    bilinCC_def, bilinCC_def, gagliardoBilin_smul_left, bilinDD_def, bilinDD_def]
  have hdd :
      (∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        ((c • u.disc) p.1 - (c • u.disc) p.2) * (φ.disc p.1 - φ.disc p.2) /
          |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)) =
      c * ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        (u.disc p.1 - u.disc p.2) * (φ.disc p.1 - φ.disc p.2) /
          |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdd, mul_add]

/-! ### 2. Two-dimensional kernel of $\widetilde{\mathcal{E}}_\alpha$ -/

/-- Linear parameterization $(c_1, c_2) \mapsto (c_1, c_2, \dots, c_2) \in \mathcal{H}_\alpha$ of
functions that are constant on each phase independently. -/
def decoupledKernelParamMap (N : ℕ) (α : ℝ) : (ℝ × ℝ) →ₗ[ℝ] HybridSpace N α where
  toFun c := ⟨GagliardoH.const α volume_Ioo_lt_top c.1, WithLp.toLp 2 (fun _ ↦ c.2)⟩
  map_add' c d := by
    refine HybridSpace.ext ?_ ?_
    · have h := congrArg HybridSpace.cont (hybridConst_add N α c.1 d.1)
      rw [HybridSpace.add_cont, hybridConst_cont, hybridConst_cont, hybridConst_cont] at h
      exact h
    · ext i
      rfl
  map_smul' r c := by
    refine HybridSpace.ext ?_ ?_
    · have h := congrArg HybridSpace.cont (hybridConst_smul N α r c.1)
      rw [HybridSpace.smul_cont, hybridConst_cont, hybridConst_cont] at h
      exact h
    · ext i
      rfl

@[simp]
theorem decoupledKernelParamMap_cont (N : ℕ) (α : ℝ) (c : ℝ × ℝ) :
    (decoupledKernelParamMap N α c).cont = GagliardoH.const α volume_Ioo_lt_top c.1 := by
  unfold decoupledKernelParamMap
  rfl

@[simp]
theorem decoupledKernelParamMap_disc (N : ℕ) (α : ℝ) (c : ℝ × ℝ) :
    (decoupledKernelParamMap N α c).disc = WithLp.toLp 2 (fun _ ↦ c.2) := by
  unfold decoupledKernelParamMap
  rfl

@[simp]
theorem decoupledKernelParamMap_coeff {N : ℕ} {α : ℝ} (c : ℝ × ℝ) {k : ℕ}
    (hk : k ∈ hybridDiscreteNodes N) : (decoupledKernelParamMap N α c).coeff k = c.2 := by
  rw [HybridSpace.coeff_def, dite_eq_left hk]
  rfl

/-- Two-phase constant subspace $\{(c_1, c_2, \dots, c_2) : c_1, c_2 \in \mathbb{R}\}$ forming the
kernel of the decoupled energy $\widetilde{\mathcal{E}}_\alpha$. -/
def decoupledKernel (N : ℕ) (α : ℝ) : Submodule ℝ (HybridSpace N α) :=
  LinearMap.range (decoupledKernelParamMap N α)

/-- Injectivity of `decoupledKernelParamMap` when $1 \le N$. -/
theorem decoupledKernelParamMap_injective {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    Function.Injective (decoupledKernelParamMap N α) := by
  intro c d h
  have hp1 : c.1 = d.1 := by
    have hm := congrArg (fun u : HybridSpace N α ↦ unitIntervalMean u.cont.toLp) h
    simpa only [decoupledKernelParamMap_cont, gagliardoConst_toLp_eq_unitIntervalConstLp,
      unitIntervalMean_constLp] using hm
  have hp2 : c.2 = d.2 := by
    have hd := congrArg (fun u : HybridSpace N α ↦ u.disc ⟨0, hN⟩) h
    simpa only [decoupledKernelParamMap_disc, WithLp.ofLp_toLp] using hd
  exact Prod.ext hp1 hp2

/-- Dimension of the decoupled kernel (Remark 4.5, Proposition 5.1(ii)): $\dim \ker
\widetilde{\mathcal{E}}_\alpha = 2$ for $1 \le N$. -/
theorem finrank_decoupledKernel {N : ℕ} (hN : 1 ≤ N) (α : ℝ) :
    Module.finrank ℝ (decoupledKernel N α) = 2 := by
  rw [decoupledKernel, LinearMap.finrank_range_of_inj (decoupledKernelParamMap_injective hN α),
    Module.finrank_prod, Module.finrank_self]

/-- Kernel characterization of $\widetilde{\mathcal{E}}_\alpha$ (Remark 4.5, Proposition 5.1(ii)):
$\widetilde{\mathcal{E}}_\alpha(u) = 0$ if and only if $u$ belongs to `decoupledKernel N α`. -/
theorem decoupledEnergy_eq_zero_iff {N : ℕ} (α : ℝ) (u : HybridSpace N α) :
    decoupledEnergy α u = 0 ↔ u ∈ decoupledKernel N α := by
  constructor
  · intro hu
    rw [decoupledEnergy_def] at hu
    have hcc_nn : 0 ≤ energyCC α u.cont := by
      rw [energyCC_def]
      exact gagliardoSeminormSq_nonneg α _ u.cont
    have hdd_nn : 0 ≤ energyDD α u.disc := by
      rw [energyDD_def]
      exact Finset.sum_nonneg fun _ _ ↦
        div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hcc0 : energyCC α u.cont = 0 := by linarith only [hu, hcc_nn, hdd_nn]
    have hdd0 : energyDD α u.disc = 0 := by linarith only [hu, hcc_nn, hdd_nn]
    rcases (energyCC_eq_zero_iff_const u.cont).mp hcc0 with ⟨c₁, hc₁⟩
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · refine ⟨(c₁, 0), HybridSpace.ext hc₁.symm ?_⟩
      ext i
      exact Fin.elim0 i
    · set c₂ : ℝ := u.disc ⟨0, hN⟩
      refine ⟨(c₁, c₂), HybridSpace.ext hc₁.symm ?_⟩
      ext i
      rw [decoupledKernelParamMap_disc, WithLp.ofLp_toLp]
      by_cases hi : i = ⟨0, hN⟩
      · dsimp only [c₂]
        rw [hi]
      · rw [energyDD_def] at hdd0
        have hmem : (⟨0, hN⟩, i) ∈
            (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2) :=
          Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, Ne.symm hi⟩
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)).mp hdd0 _ hmem
        have hden_pos : 0 < |hybridNode (⟨0, hN⟩ : Fin N) - hybridNode i| ^ (1 + 2 * α) :=
          Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr
            ((hybridNode_injective N).ne (Ne.symm hi)))) _
        have hsq0 : |u.disc ⟨0, hN⟩ - u.disc i| ^ 2 = 0 :=
          (div_eq_zero_iff.mp hterm).resolve_right hden_pos.ne'
        dsimp only [c₂]
        exact sub_eq_zero.mp (abs_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
  · rintro ⟨c, rfl⟩
    rw [decoupledEnergy_def, decoupledKernelParamMap_cont, decoupledKernelParamMap_disc,
      energyCC_def, gagliardoSeminormSq_const, energyDD_def, zero_add]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    simp only [sub_self, abs_zero, zero_pow two_ne_zero, zero_div]

/-! ### 3. Two-condition decoupled Neumann solvability (Remark 4.5) -/

/-- Weak solution predicate for the decoupled Neumann problem associated with
$\widetilde{\mathcal{E}}_\alpha$. -/
def IsDecoupledNeumannWeakSolution {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) : Prop :=
  ∀ φ : HybridSpace N α,
    decoupledBilin α u φ = ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N

/-- Unfolding lemma for `IsDecoupledNeumannWeakSolution`. -/
theorem isDecoupledNeumannWeakSolution_iff {N : ℕ} (α : ℝ) (f : Lp ℝ 2 (hybridMeasure N))
    (u : HybridSpace N α) :
    IsDecoupledNeumannWeakSolution α f u ↔
      ∀ φ : HybridSpace N α,
        decoupledBilin α u φ = ∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N :=
  Iff.rfl

private def contMeanCLM (α : ℝ) : StrongDual ℝ (GagliardoH α (Set.Ioo (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ unitIntervalMean v.toLp
      map_add' := fun v₁ v₂ ↦ by
        rw [unitIntervalMean_def, unitIntervalMean_def, unitIntervalMean_def, GagliardoH.toLp_add]
        refine (integral_congr_ae (Lp.coeFn_add _ _)).trans (integral_add ?_ ?_) <;>
          exact integrableOn_Ioo_of_memLp_two (Lp.memLp _)
      map_smul' := fun c v ↦ by
        rw [unitIntervalMean_def, unitIntervalMean_def, GagliardoH.toLp_smul,
          RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c v.toLp] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul] }
    1 fun v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, one_mul]
      exact le_of_sq_le_sq
        ((abs_unitIntervalMean_sq_le_norm_sq v.toLp).trans
          (pow_le_pow_left₀ (norm_nonneg _) v.norm_toLp_le 2))
        (norm_nonneg v)

private lemma contMeanCLM_apply (α : ℝ) (v : GagliardoH α (Set.Ioo (0 : ℝ) 1)) :
    contMeanCLM α v = unitIntervalMean v.toLp := by
  unfold contMeanCLM
  exact LinearMap.mkContinuous_apply _ _ _ v

private def contMeanZeroSubspace (α : ℝ) :
    Submodule ℝ (GagliardoH α (Set.Ioo (0 : ℝ) 1)) :=
  LinearMap.ker (contMeanCLM α).toLinearMap

private lemma norm_toLp_sq_le_half_gagliardoSeminormSq {α : ℝ} (hα : 0 < α)
    {v : GagliardoH α (Set.Ioo (0 : ℝ) 1)} (hv : unitIntervalMean v.toLp = 0) :
    ‖v.toLp‖ ^ 2 ≤ (1 / 2 : ℝ) * gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v := by
  set μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)
  have hfin : Fact (volume (Set.Ioo (0 : ℝ) 1) < ⊤) := ⟨by simp [Real.volume_Ioo]⟩
  have hz : unitIntervalConstLp (0 : ℝ) = 0 :=
    Lp.ext ((unitIntervalConstLp_coeFn 0).trans (Lp.coeFn_zero ℝ 2 _).symm)
  have hinner : ∀ x : ℝ,
      (∫ y in Set.Ioo (0 : ℝ) 1, ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2) =
        ((v.toLp : ℝ → ℝ) x) ^ 2 + ‖v.toLp‖ ^ 2 := fun x ↦ by
    have h := integral_Ioo_abs_sub_sq_eq_unitIntervalMean v.toLp ((v.toLp : ℝ → ℝ) x)
    rw [hv, hz, sub_zero, sub_zero, sq_abs] at h
    rw [← h]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    exact (sq_abs _).symm
  have hv_sq : Integrable (fun x : ℝ ↦ ((v.toLp : ℝ → ℝ) x) ^ 2) μ₀ :=
    (Lp.memLp v.toLp).integrable_sq
  have hv_sq_int : (∫ x in Set.Ioo (0 : ℝ) 1, ((v.toLp : ℝ → ℝ) x) ^ 2) = ‖v.toLp‖ ^ 2 := by
    have h := norm_sq_sub_unitIntervalConstLp v.toLp 0
    rw [hz, sub_zero] at h
    rw [h]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [sub_zero, sq_abs]
  have hdouble :
      (∫ x in Set.Ioo (0 : ℝ) 1,
        ∫ y in Set.Ioo (0 : ℝ) 1, ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2) =
      2 * ‖v.toLp‖ ^ 2 := by
    simp_rw [hinner]
    rw [integral_add hv_sq (integrable_const _), hv_sq_int, setIntegral_const, Measure.real,
      Real.volume_Ioo]
    norm_num
    ring
  have hprod :
      Integrable (fun z : ℝ × ℝ ↦
        ((v.toLp : ℝ → ℝ) z.1 - (v.toLp : ℝ → ℝ) z.2) ^ 2 / |z.1 - z.2| ^ (1 + 2 * α))
        (μ₀.prod μ₀) := by
    simpa only [Module.finrank_self, Nat.cast_one, Real.norm_eq_abs] using
      integrable_gagliardoSeminormSq_prod α (Set.Ioo (0 : ℝ) 1) v
  have hae_int : ∀ᵐ x ∂μ₀,
      Integrable (fun y : ℝ ↦
        ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2 / |x - y| ^ (1 + 2 * α)) μ₀ :=
    hprod.prod_right_ae
  have houter_int :
      Integrable (fun x : ℝ ↦ ∫ y in Set.Ioo (0 : ℝ) 1,
        ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2 / |x - y| ^ (1 + 2 * α)) μ₀ :=
    hprod.integral_prod_left
  have hinner_mono : ∀ᵐ x ∂μ₀,
      (∫ y in Set.Ioo (0 : ℝ) 1, ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2) ≤
        ∫ y in Set.Ioo (0 : ℝ) 1,
          ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2 / |x - y| ^ (1 + 2 * α) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hae_int] with x hx hx_int
    have hy_int1 :
        Integrable (fun y : ℝ ↦ ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2) μ₀ :=
      ((memLp_const ((v.toLp : ℝ → ℝ) x)).sub (Lp.memLp v.toLp)).integrable_sq
    refine integral_mono_ae hy_int1 hx_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
    have hle : |x - y| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hden_pos : 0 < |x - y| ^ (1 + 2 * α) :=
        Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _
      have hden_le : |x - y| ^ (1 + 2 * α) ≤ 1 :=
        Real.rpow_le_one (abs_nonneg _) hle (by linarith)
      exact (le_div_iff₀ hden_pos).mpr (mul_le_of_le_one_right (sq_nonneg _) hden_le)
  have houter_lhs_int :
      Integrable (fun x : ℝ ↦
        ∫ y in Set.Ioo (0 : ℝ) 1, ((v.toLp : ℝ → ℝ) x - (v.toLp : ℝ → ℝ) y) ^ 2) μ₀ :=
    (hv_sq.add (integrable_const _)).congr (ae_of_all _ fun x ↦ (hinner x).symm)
  have hmono := integral_mono_ae houter_lhs_int houter_int hinner_mono
  rw [hdouble, ← gagliardoSeminormSq_real_eq_integral] at hmono
  linarith only [hmono]

private lemma exists_contMeanZero_weak {α : ℝ} (hα : 0 < α) {N : ℕ}
    (f : Lp ℝ 2 (hybridMeasure N))
    (hf_cont : ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x = 0) :
    ∃ u₀ : GagliardoH α (Set.Ioo (0 : ℝ) 1), ∀ ψ : GagliardoH α (Set.Ioo (0 : ℝ) 1),
      bilinCC α u₀ ψ = ⟪hybridL2Cont N f, ψ.toLp⟫_ℝ := by
  have : CompleteSpace (contMeanZeroSubspace α) :=
    (isClosed_singleton.preimage (contMeanCLM α).continuous).completeSpace_coe
  let ι := (contMeanZeroSubspace α).subtypeL
  let B₀ := (((gagliardoBilinCLM α (Set.Ioo (0 : ℝ) 1)).comp ι).flip.comp ι).flip
  let ℓ_full : StrongDual ℝ (GagliardoH α (Set.Ioo (0 : ℝ) 1)) :=
    (InnerProductSpace.toDual ℝ
      (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1))) (hybridL2Cont N f)).comp
      (GagliardoH.toLpCLM α (Set.Ioo (0 : ℝ) 1))
  let ℓ₀ := ℓ_full.comp ι
  have hB₀ : ∀ u v : contMeanZeroSubspace α,
      B₀ u v = gagliardoBilin α (Set.Ioo (0 : ℝ) 1) u.1 v.1 := fun u v ↦ by
    simp only [B₀, ι, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, gagliardoBilinCLM_apply]
  have hℓ₀ : ∀ v : contMeanZeroSubspace α, ℓ₀ v = ⟪hybridL2Cont N f, v.1.toLp⟫_ℝ := fun v ↦ by
    simp only [ℓ₀, ℓ_full, ι, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, GagliardoH.toLpCLM_apply, InnerProductSpace.toDual_apply_apply]
  have hB₀_coerc : IsCoercive B₀ := by
    refine ⟨(2 / 3 : ℝ), by norm_num, fun v ↦ ?_⟩
    have hv_mean : unitIntervalMean v.1.toLp = 0 :=
      (contMeanCLM_apply α v.1).symm.trans (LinearMap.mem_ker.mp v.2)
    have hpoinc := norm_toLp_sq_le_half_gagliardoSeminormSq hα hv_mean
    have hnorm := GagliardoH.norm_sq_eq α (Set.Ioo (0 : ℝ) 1) v.1
    rw [hB₀, gagliardoBilin_self, mul_assoc, ← sq]
    change (2 / 3 : ℝ) * ‖v.1‖ ^ 2 ≤ gagliardoSeminormSq α (Set.Ioo (0 : ℝ) 1) v.1
    linarith only [hpoinc, hnorm]
  rcases hB₀_coerc.exists_forall_eq ℓ₀ with ⟨u₀, hu₀⟩
  refine ⟨u₀.1, fun ψ ↦ ?_⟩
  set c₁ : ℝ := unitIntervalMean ψ.toLp
  set ψ₀_val : GagliardoH α (Set.Ioo (0 : ℝ) 1) := ψ - GagliardoH.const α volume_Ioo_lt_top c₁
  have hψ₀_mem : ψ₀_val ∈ contMeanZeroSubspace α := by
    rw [contMeanZeroSubspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      contMeanCLM_apply, contMeanCLM_apply, gagliardoConst_toLp_eq_unitIntervalConstLp,
      unitIntervalMean_constLp, sub_self]
  have hconst_rhs : ⟪hybridL2Cont N f, (GagliardoH.const α volume_Ioo_lt_top c₁).toLp⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have hae : (fun x : ℝ ↦ ⟪(hybridL2Cont N f : ℝ → ℝ) x,
        ((GagliardoH.const α volume_Ioo_lt_top c₁).toLp : ℝ → ℝ) x⟫_ℝ) =ᵐ[
        (volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)] fun x ↦ c₁ * (f : ℝ → ℝ) x := by
      filter_upwards [hybridL2Cont_coeFn N f,
        GagliardoH.coeFn_const α volume_Ioo_lt_top c₁] with x hfx hcx
      rw [hfx, hcx, RCLike.inner_apply, RCLike.conj_to_real]
    rw [integral_congr_ae hae, integral_const_mul, hf_cont, mul_zero]
  have hsub_lhs : bilinCC α u₀.1 ψ = gagliardoBilin α (Set.Ioo 0 1) u₀.1 ψ₀_val := by
    rw [bilinCC_def, gagliardoBilin_sub_right,
      gagliardoBilin_const_right α volume_Ioo_lt_top u₀.1 c₁, sub_zero]
  have hsub_rhs : ⟪hybridL2Cont N f, ψ₀_val.toLp⟫_ℝ = ⟪hybridL2Cont N f, ψ.toLp⟫_ℝ := by
    dsimp only [ψ₀_val]
    rw [GagliardoH.toLp_sub, inner_sub_right, hconst_rhs, sub_zero]
  exact hsub_lhs.trans ((hB₀ u₀ ⟨ψ₀_val, hψ₀_mem⟩).symm.trans
    ((hu₀ ⟨ψ₀_val, hψ₀_mem⟩).trans ((hℓ₀ ⟨ψ₀_val, hψ₀_mem⟩).trans hsub_rhs)))

private def discSumCLM (N : ℕ) : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ∑ i : Fin N, a i
      map_add' := fun a b ↦ by simp only [PiLp.add_apply, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, PiLp.smul_apply, Finset.mul_sum] }
    (N : ℝ) fun a ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
      calc |∑ i : Fin N, a i|
          ≤ ∑ i : Fin N, |a i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin N, ‖a‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a i
        _ = (N : ℝ) * ‖a‖ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma discSumCLM_apply (N : ℕ) (a : EuclideanSpace ℝ (Fin N)) :
    discSumCLM N a = ∑ i : Fin N, a i := by
  unfold discSumCLM
  exact LinearMap.mkContinuous_apply _ _ _ a

private def discMeanZeroSubspace (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  LinearMap.ker (discSumCLM N).toLinearMap

private lemma one_le_abs_hybridNode_sub_hybridNode {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    1 ≤ |hybridNode i - hybridNode j| := by
  have hne : (i : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hij
  rw [hybridNode_def, hybridNode_def, add_sub_add_right_eq_sub]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hneg : ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) < 0 := sub_lt_zero.mpr (Nat.cast_lt.mpr hlt)
    rw [abs_of_neg hneg]
    have h1 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hlt
    linarith
  · have hpos : (0 : ℝ) < ((i : ℕ) : ℝ) - ((j : ℕ) : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hgt)
    rw [abs_of_pos hpos]
    have h1 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hgt
    linarith

private lemma abs_hybridNode_sub_le_nat {N : ℕ} (i j : Fin N) :
    |hybridNode i - hybridNode j| ≤ (N : ℝ) := by
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i
  have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg j
  have hiN : ((i : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr i.isLt.le
  have hjN : ((j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr j.isLt.le
  rw [hybridNode_def, hybridNode_def, add_sub_add_right_eq_sub, abs_le]
  constructor <;> linarith

private def bilinDDCLM (N : ℕ) {α : ℝ} (hα : 0 < α) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ bilinDD α a b
          map_add' := fun b₁ b₂ ↦ by
            simp only [bilinDD_def, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [PiLp.add_apply]; ring
          map_smul' := fun c b ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, bilinDD_def, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            simp only [PiLp.smul_apply, smul_eq_mul]; ring }
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ by
        simp only [LinearMap.add_apply, LinearMap.coe_mk, AddHom.coe_mk, bilinDD_def,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [PiLp.add_apply]; ring
      map_smul' := fun c a ↦ LinearMap.ext fun b ↦ by
        simp only [RingHom.id_apply, LinearMap.smul_apply, LinearMap.coe_mk, AddHom.coe_mk,
          smul_eq_mul, bilinDD_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [PiLp.smul_apply, smul_eq_mul]; ring }
    (4 * (N : ℝ) * (N : ℝ)) fun a b ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs, bilinDD_def]
      calc |∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
              (a p.1 - a p.2) * (b p.1 - b p.2) /
                |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)|
          ≤ ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
              |(a p.1 - a p.2) * (b p.1 - b p.2) /
                |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
              4 * ‖a‖ * ‖b‖ := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hgap := one_le_abs_hybridNode_sub_hybridNode (Finset.mem_filter.mp hp).2
            have hden : 1 ≤ |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) :=
              Real.one_le_rpow hgap (by linarith)
            have ha1 : |a p.1| ≤ ‖a‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a p.1
            have ha2 : |a p.2| ≤ ‖a‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le a p.2
            have hb1 : |b p.1| ≤ ‖b‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b p.1
            have hb2 : |b p.2| ≤ ‖b‖ := by
              simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le b p.2
            have ha : |a p.1 - a p.2| ≤ 2 * ‖a‖ := (abs_sub _ _).trans (by linarith)
            have hb : |b p.1 - b p.2| ≤ 2 * ‖b‖ := (abs_sub _ _).trans (by linarith)
            rw [abs_div, abs_of_pos (zero_lt_one.trans_le hden), abs_mul]
            refine (div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden).trans ?_
            calc |a p.1 - a p.2| * |b p.1 - b p.2|
                ≤ (2 * ‖a‖) * (2 * ‖b‖) :=
                  mul_le_mul ha hb (abs_nonneg _) (by positivity)
              _ = 4 * ‖a‖ * ‖b‖ := by ring
        _ ≤ ∑ _p ∈ Finset.univ ×ˢ (Finset.univ : Finset (Fin N)), 4 * ‖a‖ * ‖b‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by
              positivity
        _ = 4 * (N : ℝ) * (N : ℝ) * ‖a‖ * ‖b‖ := by
            rw [Finset.sum_const, Finset.card_product, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, Nat.cast_mul]
            ring

private lemma bilinDDCLM_apply {N : ℕ} {α : ℝ} (hα : 0 < α)
    (a b : EuclideanSpace ℝ (Fin N)) : bilinDDCLM N hα a b = bilinDD α a b := by
  unfold bilinDDCLM
  exact LinearMap.mkContinuous₂_apply _ _ a b

private lemma sum_offDiag_sub_sq_eq {N : ℕ} (a : EuclideanSpace ℝ (Fin N)) :
    (∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        |a p.1 - a p.2| ^ 2) =
      2 * (N : ℝ) * ‖a‖ ^ 2 - 2 * (∑ i : Fin N, a i) ^ 2 := by
  have hsub :
      (∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
        |a p.1 - a p.2| ^ 2) =
      ∑ p ∈ Finset.univ ×ˢ (Finset.univ : Finset (Fin N)), |a p.1 - a p.2| ^ 2 := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot ↦ ?_
    rw [Finset.mem_filter] at hnot
    push Not at hnot
    rw [hnot hp, sub_self, abs_zero, zero_pow two_ne_zero]
  rw [hsub, Finset.sum_product, EuclideanSpace.norm_sq_eq]
  have hexp : (∑ i : Fin N, ∑ j : Fin N, |a i - a j| ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, (a i ^ 2 - 2 * (a i * a j) + a j ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sq_abs]
    ring
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, (a i ^ 2 - 2 * (a i * a j) + a j ^ 2)) =
        (N : ℝ) * a i ^ 2 - 2 * a i * (∑ j : Fin N, a j) + ∑ j : Fin N, a j ^ 2 := fun i ↦ by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hexp, Finset.sum_congr rfl fun i _ ↦ hrow i, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

private lemma exists_discMeanZero_weak {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 (hybridMeasure N))
    (hf_disc : ∑ k ∈ hybridDiscreteNodes N, (f : ℝ → ℝ) (k : ℝ) = 0) :
    ∃ u₁ : EuclideanSpace ℝ (Fin N), ∀ b : EuclideanSpace ℝ (Fin N),
      bilinDD α u₁ b = ⟪hybridL2Disc N f, b⟫_ℝ := by
  have : CompleteSpace (discMeanZeroSubspace N) :=
    (isClosed_singleton.preimage (discSumCLM N).continuous).completeSpace_coe
  let ι := (discMeanZeroSubspace N).subtypeL
  let B₀ := (((bilinDDCLM N hα).comp ι).flip.comp ι).flip
  let ℓ_full : StrongDual ℝ (EuclideanSpace ℝ (Fin N)) :=
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (hybridL2Disc N f)
  let ℓ₀ := ℓ_full.comp ι
  have hB₀ : ∀ a b : discMeanZeroSubspace N, B₀ a b = bilinDD α a.1 b.1 := fun a b ↦ by
    simp only [B₀, ι, ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply,
      Submodule.coe_subtypeL, Submodule.coe_subtype, bilinDDCLM_apply]
  have hℓ₀ : ∀ b : discMeanZeroSubspace N, ℓ₀ b = ⟪hybridL2Disc N f, b.1⟫_ℝ := fun b ↦ by
    simp only [ℓ₀, ℓ_full, ι, ContinuousLinearMap.comp_apply, Submodule.coe_subtypeL,
      Submodule.coe_subtype, InnerProductSpace.toDual_apply_apply]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hB₀_coerc : IsCoercive B₀ := by
    refine ⟨2 * (N : ℝ) * ((N : ℝ) ^ (1 + 2 * α))⁻¹, by positivity, fun a ↦ ?_⟩
    have ha_sum : ∑ i : Fin N, a.1 i = 0 :=
      (discSumCLM_apply N a.1).symm.trans (LinearMap.mem_ker.mp a.2)
    have hsum_sq := sum_offDiag_sub_sq_eq a.1
    rw [ha_sum, zero_pow two_ne_zero, mul_zero, sub_zero] at hsum_sq
    rw [hB₀, bilinDD_def, mul_assoc, ← sq]
    change 2 * (N : ℝ) * ((N : ℝ) ^ (1 + 2 * α))⁻¹ * ‖a.1‖ ^ 2 ≤ _
    calc 2 * (N : ℝ) * ((N : ℝ) ^ (1 + 2 * α))⁻¹ * ‖a.1‖ ^ 2
        = ((N : ℝ) ^ (1 + 2 * α))⁻¹ * (2 * (N : ℝ) * ‖a.1‖ ^ 2) := by ring
      _ = ((N : ℝ) ^ (1 + 2 * α))⁻¹ *
            ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
              |a.1 p.1 - a.1 p.2| ^ 2 := by rw [hsum_sq]
      _ = ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
            ((N : ℝ) ^ (1 + 2 * α))⁻¹ * |a.1 p.1 - a.1 p.2| ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ p ∈ (Finset.univ ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p ↦ p.1 ≠ p.2),
            (a.1 p.1 - a.1 p.2) * (a.1 p.1 - a.1 p.2) /
              |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
          have hpos : 0 < |hybridNode p.1 - hybridNode p.2| :=
            zero_lt_one.trans_le (one_le_abs_hybridNode_sub_hybridNode hne)
          have hden_le : |hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α) ≤
              (N : ℝ) ^ (1 + 2 * α) :=
            Real.rpow_le_rpow hpos.le (abs_hybridNode_sub_le_nat p.1 p.2) (by linarith)
          have hinv_le : ((N : ℝ) ^ (1 + 2 * α))⁻¹ ≤
              (|hybridNode p.1 - hybridNode p.2| ^ (1 + 2 * α))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hpos _) hden_le
          rw [sq_abs, sq, div_eq_mul_inv, mul_comm ((a.1 p.1 - a.1 p.2) * _)]
          exact mul_le_mul_of_nonneg_right hinv_le (mul_self_nonneg _)
  rcases hB₀_coerc.exists_forall_eq ℓ₀ with ⟨u₁, hu₁⟩
  refine ⟨u₁.1, fun b ↦ ?_⟩
  set c₂ : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, b i
  let b_const : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (fun _ ↦ c₂)
  set b₀_val : EuclideanSpace ℝ (Fin N) := b - b_const
  have hb₀_mem : b₀_val ∈ discMeanZeroSubspace N := by
    rw [discMeanZeroSubspace, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub,
      discSumCLM_apply, discSumCLM_apply]
    have hconst_sum : (∑ i : Fin N, b_const i) = ∑ i : Fin N, b i := by
      have hterm : ∀ i : Fin N, b_const i = c₂ := fun _ ↦ rfl
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      dsimp only [c₂]
      exact mul_inv_cancel_left₀ hN_pos.ne' _
    rw [hconst_sum, sub_self]
  have hconst_lhs : bilinDD α u₁.1 b_const = 0 := by
    rw [bilinDD_def]
    refine Finset.sum_eq_zero fun p _ ↦ ?_
    dsimp only [b_const]
    simp only [sub_self, mul_zero, zero_div]
  have hsub_lhs : bilinDD α u₁.1 b = bilinDD α u₁.1 b₀_val := by
    have hb0 : bilinDD α u₁.1 b₀_val = bilinDD α u₁.1 b - bilinDD α u₁.1 b_const := by
      rw [← bilinDDCLM_apply hα, ← bilinDDCLM_apply hα, ← bilinDDCLM_apply hα]
      exact (bilinDDCLM N hα u₁.1).map_sub b b_const
    rw [hb0, hconst_lhs, sub_zero]
  have hconst_rhs : ⟪hybridL2Disc N f, b_const⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    have hsum : (∑ i : Fin N, ⟪hybridL2Disc N f i, b_const i⟫_ℝ) =
        c₂ * ∑ k ∈ hybridDiscreteNodes N, (f : ℝ → ℝ) (k : ℝ) := by
      rw [sum_hybridDiscreteNodes_real_eq_sum_fin, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi : b_const i = c₂ := rfl
      rw [RCLike.inner_apply, RCLike.conj_to_real, hybridL2Disc_apply_hybridNode, hi]
    rw [hsum, hf_disc, mul_zero]
  have hsub_rhs : ⟪hybridL2Disc N f, b₀_val⟫_ℝ = ⟪hybridL2Disc N f, b⟫_ℝ := by
    dsimp only [b₀_val]
    rw [inner_sub_right, hconst_rhs, sub_zero]
  exact hsub_lhs.trans ((hB₀ u₁ ⟨b₀_val, hb₀_mem⟩).symm.trans
    ((hu₁ ⟨b₀_val, hb₀_mem⟩).trans ((hℓ₀ ⟨b₀_val, hb₀_mem⟩).trans hsub_rhs)))

/-- Remark 4.5 (`\label{rem:two-conditions}`, lines 719–724): the decoupled Neumann problem admits
a weak solution iff $f$ has zero mean on each phase independently, i.e.,
$\int_0^1 f(x)\,dx = 0$ and $\sum_{k=2}^{N+1} f(k) = 0$. -/
theorem decoupledNeumann_exists_iff {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α)
    (f : Lp ℝ 2 (hybridMeasure N)) :
    (∃ u : HybridSpace N α, IsDecoupledNeumannWeakSolution α f u) ↔
      (∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x = 0) ∧
        (∑ k ∈ hybridDiscreteNodes N, (f : ℝ → ℝ) (k : ℝ) = 0) := by
  have hrhs : ∀ φ : HybridSpace N α,
      (∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) =
        ⟪hybridL2Cont N f, φ.cont.toLp⟫_ℝ + ⟪hybridL2Disc N f, φ.disc⟫_ℝ := fun φ ↦ by
    have hinner_eq :
        (∫ x, (f : ℝ → ℝ) x * (φ.toHybridL2 : ℝ → ℝ) x ∂hybridMeasure N) =
          ⟪f, φ.toHybridL2⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
    rw [hinner_eq, inner_hybridL2, hybridL2Equiv_fst, hybridL2Equiv_snd]
    have hfst : (hybridL2Equiv N φ.toHybridL2).fst = φ.cont.toLp := by
      rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]; rfl
    have hsnd : (hybridL2Equiv N φ.toHybridL2).snd = φ.disc := by
      rw [HybridSpace.toHybridL2_def, LinearIsometryEquiv.apply_symm_apply]; rfl
    rw [hfst, hsnd, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  constructor
  · rintro ⟨u, hu⟩
    have htest1 := (isDecoupledNeumannWeakSolution_iff α f u).mp hu
      (decoupledKernelParamMap N α (1, 0))
    have htest2 := (isDecoupledNeumannWeakSolution_iff α f u).mp hu
      (decoupledKernelParamMap N α (0, 1))
    have hbilin1 : decoupledBilin α u (decoupledKernelParamMap N α (1, 0)) = 0 := by
      rw [decoupledBilin_def, decoupledKernelParamMap_cont, decoupledKernelParamMap_disc,
        bilinCC_def, gagliardoBilin_const_right, zero_add, bilinDD_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      simp only [sub_self, mul_zero, zero_div]
    have hbilin2 : decoupledBilin α u (decoupledKernelParamMap N α (0, 1)) = 0 := by
      rw [decoupledBilin_def, decoupledKernelParamMap_cont, decoupledKernelParamMap_disc,
        bilinCC_def, gagliardoBilin_const_right, zero_add, bilinDD_def]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      simp only [sub_self, mul_zero, zero_div]
    rw [hbilin1, hrhs, decoupledKernelParamMap_cont, decoupledKernelParamMap_disc] at htest1
    rw [hbilin2, hrhs, decoupledKernelParamMap_cont, decoupledKernelParamMap_disc] at htest2
    have hdisc0 : ⟪hybridL2Disc N f, (WithLp.toLp 2 (fun _ : Fin N ↦ (0 : ℝ)))⟫_ℝ = 0 := by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.conj_to_real, WithLp.ofLp_toLp, zero_mul]
    have hcont1 : ⟪hybridL2Cont N f, (GagliardoH.const α volume_Ioo_lt_top 1).toLp⟫_ℝ =
        ∫ x in Set.Ioo (0 : ℝ) 1, (f : ℝ → ℝ) x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hybridL2Cont_coeFn N f,
        GagliardoH.coeFn_const α volume_Ioo_lt_top 1] with x hfx h1
      rw [hfx, h1, RCLike.inner_apply, RCLike.conj_to_real, one_mul]
    have hcont0 : ⟪hybridL2Cont N f, (GagliardoH.const α volume_Ioo_lt_top 0).toLp⟫_ℝ = 0 := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).trans (integral_zero _ _)
      filter_upwards [GagliardoH.coeFn_const α volume_Ioo_lt_top 0] with x h0
      rw [h0, RCLike.inner_apply, RCLike.conj_to_real, zero_mul]
    have hdisc1 : ⟪hybridL2Disc N f, (WithLp.toLp 2 (fun _ : Fin N ↦ (1 : ℝ)))⟫_ℝ =
        ∑ k ∈ hybridDiscreteNodes N, (f : ℝ → ℝ) (k : ℝ) := by
      rw [PiLp.inner_apply, sum_hybridDiscreteNodes_real_eq_sum_fin]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [RCLike.inner_apply, RCLike.conj_to_real, hybridL2Disc_apply_hybridNode,
        WithLp.ofLp_toLp, one_mul]
    rw [hdisc0, add_zero, hcont1] at htest1
    rw [hcont0, zero_add, hdisc1] at htest2
    exact ⟨htest1.symm, htest2.symm⟩
  · rintro ⟨hf_cont, hf_disc⟩
    rcases exists_contMeanZero_weak hα f hf_cont with ⟨u₀, hu₀⟩
    rcases exists_discMeanZero_weak hN hα f hf_disc with ⟨u₁, hu₁⟩
    refine ⟨⟨u₀, u₁⟩, (isDecoupledNeumannWeakSolution_iff α f ⟨u₀, u₁⟩).mpr fun φ ↦ ?_⟩
    rw [decoupledBilin_def, hu₀ φ.cont, hu₁ φ.disc, hrhs]

end Papers.arxiv_2603_14178
