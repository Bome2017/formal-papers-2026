module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroshi Hirai, "Horospherically convex
   optimization for fractional subspace packing and its applications", arXiv:2608.13972,
   https://arxiv.org/abs/2608.13972. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13972.BrascampLiebSimple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bennett–Carbery–Christ–Tao Theorem (Theorem 4.3, `thm:BCCT`)

Unconditionally proves **Theorem 4.3** (`thm:BCCT`, `main.tex:1114-1121`) under standard Lean
axioms: for surjective linear maps `B_k : (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ)` and nonnegative
exponents `u_k ≥ 0`, the Brascamp–Lieb constant `brascampLiebConst B u` is finite if and only if
`n = ∑_k r_k u_k` and `dim V ≤ ∑_k u_k dim(B_k V)` for every subspace `V ⊆ ℝ^n`.

## Main results

* `Papers.arxiv_2608_13972.bcct_necessity`: necessity of the scaling and subspace conditions
  via anisotropic box test functions.
* `Papers.arxiv_2608_13972.bcct_sufficiency`: sufficiency by strong induction on `n`, reducing
  simple data to `simple_brascampLieb_finite` and non-simple data via critical-subspace splitting,
  Fubini's theorem, and translation invariance.
* `Papers.arxiv_2608_13972.theorem_bcct`: **Theorem 4.3** (`thm:BCCT`).
-/

public section

namespace Papers.arxiv_2608_13972

open MeasureTheory Filter Topology Real Finset Matrix Submodule
open scoped ENNReal NNReal

/-! ### Auxiliary measure-change and `ℝ≥0∞`-extension lemmas -/

section BCCTHelpers

private lemma isBrascampLiebBound_ennreal {n m : ℕ} {r : Fin m → ℕ}
    {B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ)} {u : Fin m → ℝ}
    (hu : ∀ k, 0 ≤ u k) {C : ℝ≥0∞} (hB : IsBrascampLiebBound B u C)
    (f : (k : Fin m) → (Fin (r k) → ℝ) → ℝ≥0∞) (hf : ∀ k, Measurable (f k)) :
    ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, (f k (B k x)) ^ (u k) ≤
      C * ∏ k : Fin m, (∫⁻ y : Fin (r k) → ℝ, f k y) ^ (u k) := by
  let fN (N : ℕ) (k : Fin m) (y : Fin (r k) → ℝ) : ℝ≥0 := (min (f k y) (N : ℝ≥0∞)).toNNReal
  have hfN_coe : ∀ N k y, (fN N k y : ℝ≥0∞) = min (f k y) (N : ℝ≥0∞) := fun N k y =>
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_right _ _))
  have hfN_meas : ∀ N k, Measurable (fN N k) := fun N k =>
    ENNReal.measurable_toNNReal.comp ((hf k).min measurable_const)
  have hfN_mono : ∀ k y, Monotone (fun N : ℕ => (fN N k y : ℝ≥0∞)) := fun k y N₁ N₂ hN => by
    change (fN N₁ k y : ℝ≥0∞) ≤ (fN N₂ k y : ℝ≥0∞)
    rw [hfN_coe, hfN_coe]
    exact min_le_min_left _ (Nat.cast_le.mpr hN)
  have hfN_sup : ∀ k y, ⨆ N : ℕ, (fN N k y : ℝ≥0∞) = f k y := fun k y => by
    simp_rw [hfN_coe]
    refine le_antisymm (iSup_le fun N => min_le_left _ _) ?_
    by_cases htop : f k y = ⊤
    · rw [htop]
      have hsup : (⨆ N : ℕ, min (⊤ : ℝ≥0∞) (N : ℝ≥0∞)) = ⊤ := by
        simpa using ENNReal.iSup_natCast
      rw [hsup]
    · obtain ⟨N, hN⟩ := exists_nat_gt (f k y).toReal
      refine le_iSup_of_le N ?_
      rw [le_min_iff]
      refine ⟨le_rfl, ?_⟩
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_le_ofReal hN.le).trans (by simp)
  have hprod_sup : ∀ x : Fin n → ℝ,
      ⨆ N : ℕ, (∏ k : Fin m, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) =
        ∏ k : Fin m, (f k (B k x)) ^ (u k) := fun x => by
    have hfactor : ∀ k : Fin m,
        ⨆ N : ℕ, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k) = (f k (B k x)) ^ (u k) := fun k => by
      have h1 : Tendsto (fun N : ℕ => (fN N k (B k x) : ℝ≥0∞)) atTop (𝓝 (f k (B k x))) := by
        rw [← hfN_sup k (B k x)]
        exact tendsto_atTop_iSup (hfN_mono k (B k x))
      have h2 := ((ENNReal.continuous_rpow_const (y := u k)).tendsto _).comp h1
      have h3 : Monotone (fun N : ℕ => ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) :=
        fun N₁ N₂ hN => ENNReal.rpow_le_rpow (hfN_mono k (B k x) hN) (hu k)
      exact tendsto_nhds_unique (tendsto_atTop_iSup h3) h2
    have hfin : ∀ s : Finset (Fin m),
        ⨆ N : ℕ, (∏ k ∈ s, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) =
          ∏ k ∈ s, (⨆ N : ℕ, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp_rw [Finset.prod_cons]
        rw [← ih]
        refine le_antisymm
          (iSup_le fun N => mul_le_mul'
            (le_iSup (fun N => ((fN N a (B a x) : ℝ≥0∞)) ^ (u a)) N)
            (le_iSup (fun N => ∏ k ∈ s, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) N)) ?_
        rw [ENNReal.iSup_mul]
        refine iSup_le fun M => ?_
        rw [ENNReal.mul_iSup]
        refine iSup_le fun K => le_iSup_of_le (max M K) ?_
        exact mul_le_mul'
          (ENNReal.rpow_le_rpow (hfN_mono a (B a x) (le_max_left M K)) (hu a))
          (Finset.prod_le_prod fun k _ =>
            ENNReal.rpow_le_rpow (hfN_mono k (B k x) (le_max_right M K)) (hu k))
    rw [hfin Finset.univ]
    exact Finset.prod_congr rfl fun k _ => hfactor k
  have hmeas_N : ∀ N : ℕ,
      Measurable (fun x : Fin n → ℝ => ∏ k : Fin m, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) :=
    fun N => Finset.measurable_prod _ fun k _ =>
      ((ENNReal.continuous_coe.measurable.comp (hfN_meas N k)).comp
        (B k).continuous_of_finiteDimensional.measurable).pow_const (u k)
  have hmono_N : Monotone (fun (N : ℕ) (x : Fin n → ℝ) =>
      ∏ k : Fin m, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k)) :=
    fun N₁ N₂ hN x => Finset.prod_le_prod fun k _ =>
      ENNReal.rpow_le_rpow (hfN_mono k (B k x) hN) (hu k)
  calc ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, (f k (B k x)) ^ (u k)
      = ∫⁻ x : Fin n → ℝ, ⨆ N : ℕ, ∏ k : Fin m, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k) := by
          simp_rw [hprod_sup]
    _ = ⨆ N : ℕ, ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((fN N k (B k x) : ℝ≥0∞)) ^ (u k) :=
          lintegral_iSup hmeas_N hmono_N
    _ ≤ ⨆ N : ℕ, C * ∏ k : Fin m, (∫⁻ y : Fin (r k) → ℝ, (fN N k y : ℝ≥0∞)) ^ (u k) :=
          iSup_mono fun N => hB (fN N) (hfN_meas N)
    _ ≤ C * ∏ k : Fin m, (∫⁻ y : Fin (r k) → ℝ, f k y) ^ (u k) := by
          refine iSup_le fun N => mul_le_mul' le_rfl (Finset.prod_le_prod fun k _ => ?_)
          exact ENNReal.rpow_le_rpow
            (lintegral_mono fun y => by rw [hfN_coe]; exact min_le_left _ _) (hu k)

private lemma linearEquiv_measurableEmbedding {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (e : E ≃ₗ[ℝ] F) : MeasurableEmbedding (e : E → F) :=
  (MeasurableEquiv.mk e.toEquiv
    e.toLinearMap.continuous_of_finiteDimensional.measurable
    e.symm.toLinearMap.continuous_of_finiteDimensional.measurable).measurableEmbedding

private lemma volume_fin_Icc {d : ℕ} (a b : Fin d → ℝ) :
    volume (Set.pi Set.univ fun i : Fin d => Set.Icc (a i) (b i)) =
      ∏ i : Fin d, ENNReal.ofReal (b i - a i) := by
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      (Set.pi Set.univ fun i : Fin d => Set.Icc (a i) (b i)) = _
  rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun _ _ => Real.volume_Icc

private lemma finrank_map_of_injective {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E →ₗ[ℝ] F} (hf : Function.Injective f)
    (S : Submodule ℝ E) : Module.finrank ℝ (S.map f) = Module.finrank ℝ S := by
  have heq : LinearMap.range (f.comp S.subtype) = S.map f := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  exact ((LinearEquiv.ofInjective (f.comp S.subtype) (hf.comp Subtype.val_injective)).trans
    (LinearEquiv.ofEq _ _ heq)).symm.finrank_eq

/-- Splitting linear equivalence `((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ)` for a subspace
`V` of dimension `d₁` and a complement `W` (`d₁ + d₂ = d`), together with its Lebesgue volume
Jacobian identity. -/
private lemma exists_subspace_split_equiv {d : ℕ} (V : Submodule ℝ (Fin d → ℝ)) :
    let d₁ := Module.finrank ℝ V
    let d₂ := d - d₁
    ∃ (e : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ)) (J : ℝ),
      0 < J ∧
      (∀ x₁ : Fin d₁ → ℝ, e (x₁, 0) ∈ V) ∧
      (∀ v ∈ V, ∃ x₁ : Fin d₁ → ℝ, e (x₁, 0) = v) ∧
      (∀ (g : (Fin d → ℝ) → ℝ≥0∞), Measurable g →
        ∫⁻ x : Fin d → ℝ, g x = ENNReal.ofReal J * ∫⁻ p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ), g (e p)) ∧
      (∀ s : Set ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)), MeasurableSet s →
        volume (e '' s) = ENNReal.ofReal J * volume s) := by
  intro d₁ d₂
  obtain ⟨W, hVW⟩ := Submodule.exists_isCompl V
  have hd_sum : d₁ + Module.finrank ℝ W = d := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V W
    rw [hVW.sup_eq_top, hVW.inf_eq_bot, finrank_top, finrank_bot, add_zero, Module.finrank_pi,
      Fintype.card_fin] at h1
    exact h1.symm
  have hd2_eq : Module.finrank ℝ W = d₂ := by dsimp only [d₂]; omega
  have hsum_eq : d₁ + d₂ = d := by omega
  let bV : Module.Basis (Fin d₁) ℝ V := Module.finBasis ℝ V
  let bW : Module.Basis (Fin d₂) ℝ W := (Module.finBasis ℝ W).reindex (finCongr hd2_eq)
  let eLin : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) →ₗ[ℝ] (Fin d → ℝ) :=
    (V.subtype.comp bV.equivFun.symm.toLinearMap).comp (LinearMap.fst ℝ _ _) +
      (W.subtype.comp bW.equivFun.symm.toLinearMap).comp (LinearMap.snd ℝ _ _)
  have he_inj : Function.Injective eLin := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨x₁, x₂⟩ h0
    have hsum0 : (bV.equivFun.symm x₁ : Fin d → ℝ) + (bW.equivFun.symm x₂ : Fin d → ℝ) = 0 := h0
    have hv_mem_W : (bV.equivFun.symm x₁ : Fin d → ℝ) ∈ W := by
      have : (bV.equivFun.symm x₁ : Fin d → ℝ) = -(bW.equivFun.symm x₂ : Fin d → ℝ) :=
        eq_neg_of_add_eq_zero_left hsum0
      rw [this]; exact W.neg_mem (bW.equivFun.symm x₂).2
    have hv0 : (bV.equivFun.symm x₁ : Fin d → ℝ) = 0 := by
      have : (bV.equivFun.symm x₁ : Fin d → ℝ) ∈ V ⊓ W := ⟨(bV.equivFun.symm x₁).2, hv_mem_W⟩
      rwa [hVW.inf_eq_bot, Submodule.mem_bot] at this
    have hx1 : x₁ = 0 := bV.equivFun.symm.injective (Subtype.ext (by simpa using hv0))
    have hw0 : (bW.equivFun.symm x₂ : Fin d → ℝ) = 0 := by
      rw [hv0, zero_add] at hsum0; exact hsum0
    have hx2 : x₂ = 0 := bW.equivFun.symm.injective (Subtype.ext (by simpa using hw0))
    exact Prod.ext hx1 hx2
  have he_surj : Function.Surjective eLin := by
    intro x
    have hx_mem : x ∈ V ⊔ W := by rw [hVW.sup_eq_top]; trivial
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx_mem
    exact ⟨(bV.equivFun ⟨v, hv⟩, bW.equivFun ⟨w, hw⟩), by simp [eLin]⟩
  let e : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.ofBijective eLin ⟨he_inj, he_surj⟩
  -- Compare `e` with the canonical measure-preserving coordinate split `splitEquiv`.
  let splitEquiv : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) ≃ₗ[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin d₁) (Fin d₂) ℝ ℝ).symm.trans
      (LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr hsum_eq)).symm)
  let A : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) := splitEquiv.symm.trans e
  let M : Matrix (Fin d) (Fin d) ℝ := LinearMap.toMatrix' A.toLinearMap
  have hM_det : M.det ≠ 0 := by
    have hu : IsUnit (LinearMap.toMatrix (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
        A.toLinearMap).det :=
      LinearEquiv.isUnit_det A (Pi.basisFun ℝ (Fin d)) (Pi.basisFun ℝ (Fin d))
    exact hu.ne_zero
  have hmp_split : MeasurePreserving (splitEquiv : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) → (Fin d → ℝ))
      volume volume := by
    have hmp1 : MeasurePreserving
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm volume volume :=
      volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)
    have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ)
        (finSumFinEquiv.trans (finCongr hsum_eq))) volume volume :=
      volume_measurePreserving_piCongrLeft (fun _ : Fin d => ℝ)
        (finSumFinEquiv.trans (finCongr hsum_eq))
    have hEq : ((MeasurableEquiv.piCongrLeft (fun _ : Fin d => ℝ)
        (finSumFinEquiv.trans (finCongr hsum_eq))) ∘
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm) =
        (splitEquiv : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) → (Fin d → ℝ)) := by
      funext ⟨x₁, x₂⟩; funext i
      simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
        MeasurableEquiv.coe_sumPiEquivProdPi_symm, Equiv.piCongrLeft, Equiv.piCongrLeft',
        eq_rec_constant, splitEquiv, LinearEquiv.trans_apply,
        LinearEquiv.funCongrLeft_apply, Equiv.symm_symm]
      change (Equiv.sumPiEquivProdPi (fun _ : Fin d₁ ⊕ Fin d₂ => ℝ)).symm (x₁, x₂)
          ((finSumFinEquiv.trans (finCongr hsum_eq)).symm i) =
        (Equiv.sumArrowEquivProdArrow (Fin d₁) (Fin d₂) ℝ).symm (x₁, x₂)
          ((finSumFinEquiv.trans (finCongr hsum_eq)).symm i)
      cases (finSumFinEquiv.trans (finCongr hsum_eq)).symm i <;> rfl
    rw [← hEq]
    exact hmp2.comp hmp1
  have hA_eq : ∀ p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ), e p = M *ᵥ splitEquiv p := fun p => by
    have h1 : M *ᵥ splitEquiv p = A (splitEquiv p) := by
      change Matrix.toLin' M (splitEquiv p) = A (splitEquiv p)
      rw [Matrix.toLin'_toMatrix']; rfl
    rw [h1]; simp [A]
  refine ⟨e, |M.det|, abs_pos.mpr hM_det, fun x₁ => ?_, fun v hv => ?_, fun g hg => ?_,
    fun s hs => ?_⟩
  · change (bV.equivFun.symm x₁ : Fin d → ℝ) + (bW.equivFun.symm 0 : Fin d → ℝ) ∈ V
    rw [map_zero, Submodule.coe_zero, add_zero]
    exact (bV.equivFun.symm x₁).2
  · refine ⟨bV.equivFun ⟨v, hv⟩, ?_⟩
    change (bV.equivFun.symm (bV.equivFun ⟨v, hv⟩) : Fin d → ℝ) +
      (bW.equivFun.symm 0 : Fin d → ℝ) = v
    simp
  · have h1 := lintegral_comp_mulVec_of_det_ne_zero hM_det hg
    have h2 : ∫⁻ x : Fin d → ℝ, g (M *ᵥ x) =
        ∫⁻ p : (Fin d₁ → ℝ) × (Fin d₂ → ℝ), g (M *ᵥ splitEquiv p) := by
      have hme : MeasurableEmbedding (splitEquiv : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) → (Fin d → ℝ)) :=
        linearEquiv_measurableEmbedding splitEquiv
      exact (hmp_split.lintegral_comp_emb hme (fun x => g (M *ᵥ x))).symm
    rw [h2] at h1
    simp_rw [← hA_eq] at h1
    have hmul := congrArg (ENNReal.ofReal |M.det| * ·) h1
    have hcancel : ENNReal.ofReal |M.det| * ENNReal.ofReal |M.det|⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (abs_nonneg _), mul_inv_cancel₀ (abs_ne_zero.mpr hM_det),
        ENNReal.ofReal_one]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  · have himg : e '' s = M.mulVecLin '' (splitEquiv '' s) := by
      rw [← Set.image_comp]; congr 1; funext p; exact hA_eq p
    rw [himg, Measure.addHaar_image_linearMap,
      show M.mulVecLin = Matrix.toLin' M from rfl, LinearMap.det_toLin']
    congr 1
    have hme : MeasurableEmbedding (splitEquiv : ((Fin d₁ → ℝ) × (Fin d₂ → ℝ)) → (Fin d → ℝ)) :=
      linearEquiv_measurableEmbedding splitEquiv
    have hpre : splitEquiv ⁻¹' (splitEquiv '' s) = s := Set.preimage_image_eq s splitEquiv.injective
    have hmeas_img : MeasurableSet (splitEquiv '' s) := hme.measurableSet_image.mpr hs
    rw [← hmp_split.measure_preimage hmeas_img.nullMeasurableSet, hpre]

end BCCTHelpers

/-! ### Necessity of the BCCT scaling and subspace conditions -/

section BCCTNecessity

/-- **Necessity of the BCCT conditions**: if `brascampLiebConst B u < ⊤` with `u_k ≥ 0`, then
`n = ∑_k r_k u_k` and `dim V ≤ ∑_k u_k dim(B_k V)` for every subspace `V ⊆ ℝ^n`. -/
theorem bcct_necessity {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ))
    (u : Fin m → ℝ) (hu : ∀ k, 0 ≤ u k)
    (hfin : brascampLiebConst B u < ⊤) :
    (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k ∧
    ∀ V : Submodule ℝ (Fin n → ℝ),
      (Module.finrank ℝ V : ℝ) ≤
        ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k)) : ℝ) := by
  obtain ⟨C, hC⟩ := brascampLiebConst_lt_top_iff.mp hfin
  -- Part 1: For every subspace `V`, test stretched boxes of side `R` along `V` and `1` transverse.
  have hsub : ∀ V : Submodule ℝ (Fin n → ℝ),
      (Module.finrank ℝ V : ℝ) ≤
        ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k)) : ℝ) := by
    intro V
    let d := Module.finrank ℝ V
    let d' := n - d
    obtain ⟨e, J, hJ_pos, heV, _, _, he_vol⟩ := exists_subspace_split_equiv V
    let dk (k : Fin m) : ℕ := Module.finrank ℝ (V.map (B k))
    choose ek Jk hJk_pos heVk heVk_surj _ hek_vol using
      fun k => exists_subspace_split_equiv (V.map (B k))
    -- Express `ek.symm ∘ B_k ∘ e` in product coordinates `(Fin d → ℝ) × (Fin d' → ℝ)`.
    have hblock0 : ∀ (k : Fin m) (x₁ : Fin d → ℝ), ((ek k).symm (B k (e (x₁, 0)))).2 = 0 :=
      fun k x₁ => by
      have hmem : B k (e (x₁, 0)) ∈ V.map (B k) := ⟨e (x₁, 0), heV x₁, rfl⟩
      obtain ⟨y₁, hy₁⟩ := heVk_surj k _ hmem
      rw [← hy₁, LinearEquiv.symm_apply_apply]
    -- Bound the operator norms of the blocks using a single constant `M ≥ 1`.
    let L₁ (k : Fin m) : (Fin d → ℝ) →ₗ[ℝ] (Fin (dk k) → ℝ) :=
      (LinearMap.fst ℝ _ _).comp (((ek k).symm.toLinearMap.comp ((B k).comp e.toLinearMap)).comp
        (LinearMap.inl ℝ _ _))
    let L₂₁ (k : Fin m) : (Fin d' → ℝ) →ₗ[ℝ] (Fin (dk k) → ℝ) :=
      (LinearMap.fst ℝ _ _).comp (((ek k).symm.toLinearMap.comp ((B k).comp e.toLinearMap)).comp
        (LinearMap.inr ℝ _ _))
    let L₂₂ (k : Fin m) : (Fin d' → ℝ) →ₗ[ℝ] (Fin (r k - dk k) → ℝ) :=
      (LinearMap.snd ℝ _ _).comp (((ek k).symm.toLinearMap.comp ((B k).comp e.toLinearMap)).comp
        (LinearMap.inr ℝ _ _))
    let M : ℝ := 1 + ∑ k : Fin m,
      ((∑ a : Fin (dk k), ∑ j : Fin d, |(LinearMap.toMatrix' (L₁ k)) a j|) +
       (∑ a : Fin (dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₁ k)) a j|) +
       (∑ a : Fin (r k - dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₂ k)) a j|))
    have hM1 : 1 ≤ M := by
      have : 0 ≤ ∑ k : Fin m,
          ((∑ a : Fin (dk k), ∑ j : Fin d, |(LinearMap.toMatrix' (L₁ k)) a j|) +
           (∑ a : Fin (dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₁ k)) a j|) +
           (∑ a : Fin (r k - dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₂ k)) a j|)) :=
        Finset.sum_nonneg fun k _ => add_nonneg (add_nonneg
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      linarith
    have hM_pos : 0 < M := by linarith
    have hbox_ineq : ∀ R : ℝ, 1 ≤ R →
        J * ((2 : ℝ) ^ n * R ^ d) ≤
          (C : ℝ) * (∏ k : Fin m, (Jk k * ((2 * M) ^ r k * R ^ dk k)) ^ (u k)) := fun R hR1 => by
      have hR_pos : 0 < R := by linarith
      let Sdom : Set ((Fin d → ℝ) × (Fin d' → ℝ)) :=
        (Set.pi Set.univ fun _ : Fin d => Set.Icc (-R) R) ×ˢ
        (Set.pi Set.univ fun _ : Fin d' => Set.Icc (-1) 1)
      let Scod (k : Fin m) : Set ((Fin (dk k) → ℝ) × (Fin (r k - dk k) → ℝ)) :=
        (Set.pi Set.univ fun _ : Fin (dk k) => Set.Icc (-(M * R)) (M * R)) ×ˢ
        (Set.pi Set.univ fun _ : Fin (r k - dk k) => Set.Icc (-M) M)
      have hSdom_m : MeasurableSet Sdom :=
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      have hScod_m : ∀ k, MeasurableSet (Scod k) := fun k =>
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod
          (MeasurableSet.univ_pi fun _ => measurableSet_Icc)
      let Tcod (k : Fin m) : Set (Fin (r k) → ℝ) := (ek k) '' (Scod k)
      have hTcod_m : ∀ k, MeasurableSet (Tcod k) := fun k =>
        (linearEquiv_measurableEmbedding (ek k)).measurableSet_image.mpr (hScod_m k)
      let f (k : Fin m) : (Fin (r k) → ℝ) → ℝ≥0 := Set.indicator (Tcod k) (fun _ => 1)
      have hf_m : ∀ k, Measurable (f k) := fun k => measurable_const.indicator (hTcod_m k)
      have hBL := hC f hf_m
      -- Show `x ∈ e '' Sdom → B_k x ∈ Tcod k`.
      have himg_sub : ∀ k, ∀ x ∈ e '' Sdom, B k x ∈ Tcod k := fun k x hx => by
        obtain ⟨⟨x₁, x₂⟩, ⟨hx₁, hx₂⟩, rfl⟩ := hx
        refine ⟨(ek k).symm (B k (e (x₁, x₂))), ?_, LinearEquiv.apply_symm_apply _ _⟩
        have hdecomp : (ek k).symm (B k (e (x₁, x₂))) =
            (L₁ k x₁ + L₂₁ k x₂, L₂₂ k x₂) := by
          have hpair : (x₁, x₂) = (x₁, 0) + (0, x₂) := by ext <;> simp
          rw [hpair, map_add, map_add, map_add]
          ext a
          · rfl
          · simp [hblock0 k x₁, L₂₂]
        rw [hdecomp]
        have hbound_mat : ∀ {p q : ℕ} (L : (Fin q → ℝ) →ₗ[ℝ] (Fin p → ℝ)) (v : Fin q → ℝ) (Bnd : ℝ),
            (∀ j, |v j| ≤ Bnd) → 0 ≤ Bnd → ∀ a : Fin p,
              |L v a| ≤ (∑ a' : Fin p, ∑ j : Fin q, |(LinearMap.toMatrix' L) a' j|) * Bnd :=
          fun {p q} L v Bnd hv hBnd a => by
            have hv_eq : L v a = ∑ j : Fin q, (LinearMap.toMatrix' L) a j * v j := by
              have h : (LinearMap.toMatrix' L *ᵥ v) a = L v a :=
                congrFun (LinearMap.ext_iff.mp (Matrix.toLin'_toMatrix' L) v) a
              rw [← h]; rfl
            rw [hv_eq]
            calc |∑ j : Fin q, (LinearMap.toMatrix' L) a j * v j|
                ≤ ∑ j : Fin q, |(LinearMap.toMatrix' L) a j * v j| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j : Fin q, |(LinearMap.toMatrix' L) a j| * Bnd := by
                  refine Finset.sum_le_sum fun j _ => ?_
                  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
              _ = (∑ j : Fin q, |(LinearMap.toMatrix' L) a j|) * Bnd := (Finset.sum_mul _ _ _).symm
              _ ≤ (∑ a' : Fin p, ∑ j : Fin q, |(LinearMap.toMatrix' L) a' j|) * Bnd :=
                  mul_le_mul_of_nonneg_right (Finset.single_le_sum
                    (f := fun a' : Fin p => ∑ j : Fin q, |(LinearMap.toMatrix' L) a' j|)
                    (fun a' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                      (Finset.mem_univ a)) hBnd
        have hM_k : (∑ a : Fin (dk k), ∑ j : Fin d, |(LinearMap.toMatrix' (L₁ k)) a j|) +
            (∑ a : Fin (dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₁ k)) a j|) +
            (∑ a : Fin (r k - dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₂ k)) a j|) ≤ M := by
          have h1 := Finset.single_le_sum (f := fun k' : Fin m =>
            (∑ a : Fin (dk k'), ∑ j : Fin d, |(LinearMap.toMatrix' (L₁ k')) a j|) +
            (∑ a : Fin (dk k'), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₁ k')) a j|) +
            (∑ a : Fin (r k' - dk k'), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₂ k')) a j|))
            (fun k' _ => add_nonneg (add_nonneg
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _))
            (Finset.mem_univ k)
          dsimp only [M]; linarith
        refine ⟨fun a _ => abs_le.mp ?_, fun a _ => abs_le.mp ?_⟩
        · have hb1 := hbound_mat (L₁ k) x₁ R (fun j => abs_le.mpr (hx₁ j trivial)) hR_pos.le a
          have hb2 := hbound_mat (L₂₁ k) x₂ 1 (fun j => abs_le.mpr (hx₂ j trivial)) zero_le_one a
          have h3 : 0 ≤ ∑ a' : Fin (r k -
            dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₂ k)) a' j| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          have h2nn : 0 ≤ ∑ a' : Fin (dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₁ k)) a' j| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          calc |(L₁ k x₁ + L₂₁ k x₂) a|
              ≤ |L₁ k x₁ a| + |L₂₁ k x₂ a| := abs_add_le _ _
            _ ≤ (∑ a', ∑ j, |(LinearMap.toMatrix' (L₁ k)) a' j|) * R +
                (∑ a', ∑ j, |(LinearMap.toMatrix' (L₂₁ k)) a' j|) * R := by nlinarith
            _ ≤ M * R := by nlinarith
        · have hb := hbound_mat (L₂₂ k) x₂ 1 (fun j => abs_le.mpr (hx₂ j trivial)) zero_le_one a
          have h1nn : 0 ≤ ∑ a' : Fin (dk k), ∑ j : Fin d, |(LinearMap.toMatrix' (L₁ k)) a' j| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          have h2nn : 0 ≤ ∑ a' : Fin (dk k), ∑ j : Fin d', |(LinearMap.toMatrix' (L₂₁ k)) a' j| :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
      -- Lower bound LHS by `volume (e '' Sdom)` and evaluate RHS exactly!
      have hlhs_ge : volume (e '' Sdom) ≤
          ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k) := by
        calc volume (e '' Sdom)
            = ∫⁻ x : Fin n → ℝ, (e '' Sdom).indicator (fun _ => (1 : ℝ≥0∞)) x := by
              rw [lintegral_indicator
                ((linearEquiv_measurableEmbedding e).measurableSet_image.mpr hSdom_m),
                setLIntegral_const, one_mul]
          _ ≤ ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k) := by
              refine lintegral_mono fun x => ?_
              by_cases hx : x ∈ e '' Sdom
              · simp only [Set.indicator_of_mem hx]
                have hprod1 : ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k) = 1 :=
                  Finset.prod_eq_one fun k _ => by
                    simp [f, Set.indicator_of_mem (himg_sub k x hx)]
                rw [hprod1]
              · simp [Set.indicator_of_notMem hx]
      have hvol_dom : volume (e '' Sdom) = ENNReal.ofReal (J * ((2 : ℝ) ^ n * R ^ d)) := by
        rw [he_vol Sdom hSdom_m, Measure.volume_eq_prod, Measure.prod_prod,
          volume_fin_Icc, volume_fin_Icc]
        simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hd_add : d + d' = n := by
          have : d ≤ n := by
            simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le V
          omega
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hJ_pos.le]
        congr 1
        have h1 : (R + R) ^ d * ((1 : ℝ) + 1) ^ d' = (2 : ℝ) ^ (d + d') * R ^ d := by
          rw [show R + R = 2 * R by ring, show (1 : ℝ) + 1 = 2 by ring, mul_pow, pow_add]; ring
        rw [h1, hd_add]
      have hvol_cod : ∀ k : Fin m, ∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞) =
          ENNReal.ofReal (Jk k * ((2 * M) ^ r k * R ^ dk k)) := fun k => by
        have hf_ind : (fun y => (f k y : ℝ≥0∞)) = (Tcod k).indicator (fun _ => 1) := by
          ext y; by_cases hy : y ∈ Tcod k <;> simp [f, hy]
        rw [hf_ind, lintegral_indicator (hTcod_m k), setLIntegral_const, one_mul,
          hek_vol k (Scod k) (hScod_m k), Measure.volume_eq_prod, Measure.prod_prod,
          volume_fin_Icc, volume_fin_Icc]
        simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hdk_le : dk k ≤ r k := by
          simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (V.map (B k))
        have hdk_add : dk k + (r k - dk k) = r k := Nat.add_sub_of_le hdk_le
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (hJk_pos k).le]
        congr 1
        have h1 : (M * R + M * R) ^ dk k * (M + M) ^ (r k - dk k) =
            (2 * M) ^ (dk k + (r k - dk k)) * R ^ dk k := by
          rw [show M * R + M * R = (2 * M) * R by ring, show M + M = 2 * M by ring, mul_pow,
            pow_add]; ring
        rw [h1, hdk_add]
      have hineq_e := hlhs_ge.trans hBL
      rw [hvol_dom] at hineq_e
      simp_rw [hvol_cod] at hineq_e
      have hrhs_eq : (C : ℝ≥0∞) * ∏ k : Fin m,
            ENNReal.ofReal (Jk k * ((2 * M) ^ r k * R ^ dk k)) ^ (u k) =
          ENNReal.ofReal ((C : ℝ) * ∏ k : Fin m, (Jk k * ((2 * M) ^ r k * R ^ dk k)) ^ (u k)) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_mul (NNReal.coe_nonneg C),
          ENNReal.ofReal_prod_of_nonneg fun k _ => Real.rpow_nonneg
            (mul_nonneg (hJk_pos k).le (by positivity)) _]
        congr 1
        refine Finset.prod_congr rfl fun k _ =>
          ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hJk_pos k).le (by positivity)) (hu k)
      rw [hrhs_eq] at hineq_e
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg C)
        (Finset.prod_nonneg fun k _ => Real.rpow_nonneg
          (mul_nonneg (hJk_pos k).le (by positivity)) _))).mp hineq_e
    -- Extract exponent inequality as `R → ∞`!
    by_contra hlt
    push Not at hlt
    set α : ℝ := (d : ℝ) - ∑ k : Fin m, u k * (dk k : ℝ)
    have hα_pos : 0 < α := sub_pos.mpr hlt
    let Cconst : ℝ := ((C : ℝ) * ∏ k : Fin m, (Jk k * (2 * M) ^ r k) ^ (u k)) / (J * 2 ^ n)
    have hpow_le : ∀ R : ℝ, 1 ≤ R → R ^ α ≤ Cconst := fun R hR1 => by
      have hR_pos : 0 < R := by linarith
      have h1 := hbox_ineq R hR1
      have hfac : ∏ k : Fin m, (Jk k * ((2 * M) ^ r k * R ^ dk k)) ^ (u k) =
          (∏ k : Fin m, (Jk k * (2 * M) ^ r k) ^ (u k)) *
            R ^ (∑ k : Fin m, u k * (dk k : ℝ)) := by
        have h2 : ∀ k : Fin m, (Jk k * ((2 * M) ^ r k * R ^ dk k)) ^ (u k) =
            (Jk k * (2 * M) ^ r k) ^ (u k) * R ^ (u k * (dk k : ℝ)) := fun k => by
          rw [← mul_assoc,
            Real.mul_rpow (mul_nonneg (hJk_pos k).le (by positivity)) (by positivity),
            ← Real.rpow_natCast R (dk k), ← Real.rpow_mul hR_pos.le, mul_comm (dk k : ℝ)]
        simp_rw [h2, Finset.prod_mul_distrib, Real.rpow_sum_of_pos hR_pos]
      rw [hfac] at h1
      have hpow_split : R ^ d = R ^ α * R ^ (∑ k : Fin m, u k * (dk k : ℝ)) := by
        rw [← Real.rpow_add hR_pos, ← Real.rpow_natCast]
        congr 1; dsimp only [α]; ring
      rw [hpow_split] at h1
      have hpos_rhs : 0 < R ^ (∑ k : Fin m, u k * (dk k : ℝ)) := Real.rpow_pos_of_pos hR_pos _
      have hpos_den : 0 < J * 2 ^ n := mul_pos hJ_pos (by positivity)
      rw [le_div_iff₀ hpos_den]
      nlinarith
    have htop := tendsto_rpow_atTop hα_pos
    obtain ⟨R, hR1, hRgt⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
      (htop.eventually (Filter.Ioi_mem_atTop Cconst))).exists
    linarith [hpow_le R hR1]
  -- Part 2: Scaling equality `n = ∑ r_k u_k`!
  -- From `V = ⊤`, `hsub ⊤` ALREADY gives `n ≤ ∑ r_k u_k` (wait: for `B_k` arbitrary, `V = ⊤` gives
  -- `dim(range B_k) ≤ r_k`, so `n ≤ ∑ u_k r_k`!).
  -- For the reverse inequality `∑ r_k u_k ≤ n`, test cubes of side `R` with `0 < R ≤ 1`!
  have hle_scale : (n : ℝ) ≤ ∑ k : Fin m, (r k : ℝ) * u k := by
    have htop := hsub ⊤
    rw [finrank_top, Module.finrank_pi, Fintype.card_fin] at htop
    refine htop.trans (Finset.sum_le_sum fun k _ => ?_)
    have hrk : Module.finrank ℝ ((⊤ : Submodule ℝ (Fin n → ℝ)).map (B k)) ≤ r k := by
      simpa [Module.finrank_pi, Fintype.card_fin] using
        Submodule.finrank_le ((⊤ : Submodule ℝ (Fin n → ℝ)).map (B k))
    rw [mul_comm (r k : ℝ)]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hrk) (hu k)
  have hge_scale : ∑ k : Fin m, (r k : ℝ) * u k ≤ (n : ℝ) := by
    let M : ℝ := 1 + ∑ k : Fin m, ∑ a : Fin (r k), ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a j|
    have hM_pos : 0 < M := by
      have : 0 ≤ ∑ k : Fin m, ∑ a : Fin (r k), ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    have hcube : ∀ R : ℝ, 0 < R →
        (2 : ℝ) ^ n * R ^ n ≤
          (C : ℝ) * (∏ k : Fin m, (2 * M) ^ ((r k : ℝ) * u k)) *
            R ^ (∑ k : Fin m, (r k : ℝ) * u k) := fun R hR => by
      let Sdom : Set (Fin n → ℝ) := Set.pi Set.univ fun _ => Set.Icc (-R) R
      let Scod (k : Fin m) : Set (Fin (r k) → ℝ) :=
        Set.pi Set.univ fun _ => Set.Icc (-(M * R)) (M * R)
      have hSdom_m : MeasurableSet Sdom := MeasurableSet.univ_pi fun _ => measurableSet_Icc
      have hScod_m : ∀ k, MeasurableSet (Scod k) := fun k =>
        MeasurableSet.univ_pi fun _ => measurableSet_Icc
      let f (k : Fin m) : (Fin (r k) → ℝ) → ℝ≥0 := Set.indicator (Scod k) (fun _ => 1)
      have hBL := hC f (fun k => measurable_const.indicator (hScod_m k))
      have hsub_dom : ∀ k, ∀ x ∈ Sdom, B k x ∈ Scod k := fun k x hx a _ => by
        have hBx : B k x a = ∑ j : Fin n, (LinearMap.toMatrix' (B k)) a j * x j := by
          have h : (LinearMap.toMatrix' (B k) *ᵥ x) a = B k x a :=
            congrFun (LinearMap.ext_iff.mp (Matrix.toLin'_toMatrix' (B k)) x) a
          rw [← h]; rfl
        apply abs_le.mp
        rw [hBx]
        calc |∑ j : Fin n, (LinearMap.toMatrix' (B k)) a j * x j|
            ≤ ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a j * x j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a j| * R := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr (hx j trivial))
                (abs_nonneg _)
          _ = (∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a j|) * R := (Finset.sum_mul _ _ _).symm
          _ ≤ M * R := by
              refine mul_le_mul_of_nonneg_right ?_ hR.le
              have h1 : ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a j| ≤
                  ∑ a' : Fin (r k), ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a' j| :=
                Finset.single_le_sum
                  (f := fun a' : Fin (r k) => ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a' j|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  (Finset.mem_univ a)
              have h2 : ∑ a' : Fin (r k), ∑ j : Fin n, |(LinearMap.toMatrix' (B k)) a' j| ≤
                  ∑ k' : Fin m, ∑ a' : Fin (r k'), ∑ j : Fin n,
                    |(LinearMap.toMatrix' (B k')) a' j| :=
                Finset.single_le_sum
                  (f := fun k' : Fin m =>
                    ∑ a' : Fin (r k'), ∑ j : Fin n, |(LinearMap.toMatrix' (B k')) a' j|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ =>
                    Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
              dsimp only [M]; linarith
      have hlhs_ge : ENNReal.ofReal ((2 : ℝ) ^ n * R ^ n) ≤
          ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k) := by
        have hvol : volume Sdom = ENNReal.ofReal ((2 : ℝ) ^ n * R ^ n) := by
          rw [volume_fin_Icc]
          simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          rw [← ENNReal.ofReal_pow (by positivity), show R + R = 2 * R by ring, mul_pow]
        rw [← hvol]
        calc volume Sdom = ∫⁻ x : Fin n → ℝ, Sdom.indicator (fun _ => (1 : ℝ≥0∞)) x := by
              rw [lintegral_indicator hSdom_m, setLIntegral_const, one_mul]
          _ ≤ ∫⁻ x : Fin n → ℝ, ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k) := by
              refine lintegral_mono fun x => ?_
              by_cases hx : x ∈ Sdom
              · simp only [Set.indicator_of_mem hx]
                rw [Finset.prod_eq_one fun k _ => by simp [f,
                  Set.indicator_of_mem (hsub_dom k x hx)]]
              · simp [Set.indicator_of_notMem hx]
      have hvol_cod : ∀ k : Fin m, ∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞) =
          ENNReal.ofReal ((2 * M) ^ r k * R ^ r k) := fun k => by
        have hf_ind : (fun y => (f k y : ℝ≥0∞)) = (Scod k).indicator (fun _ => 1) := by
          ext y; by_cases hy : y ∈ Scod k <;> simp [f, hy]
        rw [hf_ind, lintegral_indicator (hScod_m k), setLIntegral_const, one_mul, volume_fin_Icc]
        simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← ENNReal.ofReal_pow (by positivity), show M * R + M * R = (2 * M) * R by ring, mul_pow]
      have hineq := hlhs_ge.trans hBL
      simp_rw [hvol_cod] at hineq
      have hrhs_eq : (C : ℝ≥0∞) * ∏ k : Fin m, ENNReal.ofReal ((2 * M) ^ r k * R ^ r k) ^ (u k) =
          ENNReal.ofReal ((C : ℝ) * (∏ k : Fin m, (2 * M) ^ ((r k : ℝ) * u k)) *
            R ^ (∑ k : Fin m, (r k : ℝ) * u k)) := by
        rw [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_mul (mul_nonneg (NNReal.coe_nonneg C)
            (Finset.prod_nonneg fun k _ => by positivity)),
          ENNReal.ofReal_mul (NNReal.coe_nonneg C), mul_assoc]
        congr 1
        rw [ENNReal.ofReal_prod_of_nonneg fun k _ => by positivity,
          Real.rpow_sum_of_pos hR, ENNReal.ofReal_prod_of_nonneg fun k _ => by positivity,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (hu k),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast (2 * M) (r k), ← Real.rpow_natCast R (r k),
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul hR.le,
          ENNReal.ofReal_mul (by positivity)]
      rw [hrhs_eq] at hineq
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (NNReal.coe_nonneg C)
        (Finset.prod_nonneg fun k _ => by positivity)) (by positivity))).mp hineq
    by_contra hlt
    push Not at hlt
    set β : ℝ := (∑ k : Fin m, (r k : ℝ) * u k) - (n : ℝ)
    have hβ_pos : 0 < β := sub_pos.mpr hlt
    let Cconst : ℝ := ((C : ℝ) * ∏ k : Fin m, (2 * M) ^ ((r k : ℝ) * u k)) / (2 : ℝ) ^ n
    have hpow_le : ∀ T : ℝ, 1 ≤ T → T ^ β ≤ Cconst := fun T hT1 => by
      have hT_pos : 0 < T := by linarith
      have h1 := hcube T⁻¹ (inv_pos.mpr hT_pos)
      have hpow_inv : (T⁻¹) ^ (∑ k : Fin m, (r k : ℝ) * u k) =
          (T⁻¹) ^ n * T ^ (-β) := by
        rw [← Real.rpow_natCast (T⁻¹) n, Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le,
          Real.inv_rpow hT_pos.le, ← Real.rpow_neg hT_pos.le, ← Real.rpow_add hT_pos]
        congr 1; dsimp only [β]; ring
      rw [hpow_inv] at h1
      have hTn_pos : 0 < (T⁻¹) ^ n := by positivity
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hstep : (2 : ℝ) ^ n ≤
        ((C : ℝ) * ∏ k : Fin m, (2 * M) ^ ((r k : ℝ) * u k)) * T ^ (-β) := by
        nlinarith
      rw [Real.rpow_neg hT_pos.le] at hstep
      have hTβ_pos : 0 < T ^ β := Real.rpow_pos_of_pos hT_pos β
      have hstep2 : (2 : ℝ) ^ n * T ^ β ≤ (C : ℝ) * ∏ k : Fin m, (2 * M) ^ ((r k : ℝ) * u k) := by
        have := mul_le_mul_of_nonneg_right hstep hTβ_pos.le
        rwa [mul_assoc, inv_mul_cancel₀ (ne_of_gt hTβ_pos), mul_one] at this
      rw [le_div_iff₀ h2n_pos]; linarith
    have htop := tendsto_rpow_atTop hβ_pos
    obtain ⟨T, hT1, hTgt⟩ := ((Filter.eventually_ge_atTop (1 : ℝ)).and
      (htop.eventually (Filter.Ioi_mem_atTop Cconst))).exists
    linarith [hpow_le T hT1]
  exact ⟨le_antisymm hle_scale hge_scale, hsub⟩

end BCCTNecessity

/-! ### Sufficiency by strong induction on `n` and Theorem 4.3 (`thm:BCCT`) -/

section BCCTSufficiency

/-- **Sufficiency of the BCCT conditions**: by strong induction on `n`, every surjective BL-datum
satisfying `n = ∑ r_k u_k` and `dim V ≤ ∑ u_k dim(B_k V)` for all `V` has `C_BL < ⊤`. -/
theorem bcct_sufficiency :
    ∀ (n m : ℕ) (r : Fin m → ℕ)
      (B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ))
      (u : Fin m → ℝ),
      (∀ k, 0 ≤ u k) →
      (∀ k, Function.Surjective (B k)) →
      (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k →
      (∀ V : Submodule ℝ (Fin n → ℝ),
        (Module.finrank ℝ V : ℝ) ≤
          ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k)) : ℝ)) →
      brascampLiebConst B u < ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m r B u hu hsurj hscale hsub
    rw [brascampLiebConst_lt_top_iff]
    cases n with
    | zero =>
      -- Base case `n = 0`: every `r k = 0` by surjectivity, and `Fin 0 → ℝ` has `volume {0} = 1`.
      have hr0 : ∀ k, r k = 0 := fun k => by
        have h1 := LinearMap.finrank_range_le (B k)
        rw [LinearMap.range_eq_top.mpr (hsurj k), finrank_top, Module.finrank_pi,
          Module.finrank_pi, Fintype.card_fin, Fintype.card_fin] at h1
        omega
      refine ⟨1, fun f _ => ?_⟩
      rw [ENNReal.coe_one, one_mul]
      have hvol0 : ∀ {d : ℕ}, d = 0 → ∀ (g : (Fin d → ℝ) → ℝ≥0∞),
          ∫⁻ x : Fin d → ℝ, g x = g 0 := fun {d} hd g => by
        subst hd
        have hconst : g = fun _ => g 0 := funext fun x => congrArg g (Subsingleton.elim x 0)
        rw [hconst, lintegral_const, show (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 by
          change (Measure.pi fun _ : Fin 0 => (volume : Measure ℝ)) Set.univ = 1
          rw [show (Set.univ : Set (Fin 0 → ℝ)) = Set.pi Set.univ fun _ => Set.univ by ext x; simp,
            Measure.pi_pi]; simp, mul_one]
      rw [hvol0 rfl]
      refine le_of_eq (Finset.prod_congr rfl fun k _ => ?_)
      rw [hvol0 (hr0 k)]
      have h0 : B k 0 = 0 := map_zero _
      rw [h0]
    | succ n' =>
      have hN1 : 1 ≤ n' + 1 := Nat.succ_pos n'
      by_cases hsimple : ∀ V : Submodule ℝ (Fin (n' + 1) → ℝ), V ≠ ⊥ → V ≠ ⊤ →
          (Module.finrank ℝ V : ℝ) <
            ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k)) : ℝ)
      · -- Simple datum: invoke `simple_brascampLieb_finite` directly!
        let Bmat (k : Fin m) : Matrix (Fin (r k)) (Fin (n' + 1)) ℝ := LinearMap.toMatrix' (B k)
        have hB_eq : ∀ k, (Bmat k).mulVecLin = B k :=
          fun k => Matrix.toLin'_toMatrix' (B k)
        have hsurj_mat : ∀ k, Function.Surjective (Bmat k).mulVecLin := fun k => by
          rw [hB_eq k]; exact hsurj k
        have hsimple_mat : ∀ V : Submodule ℝ (Fin (n' + 1) → ℝ), V ≠ ⊥ → V ≠ ⊤ →
            (Module.finrank ℝ V : ℝ) <
              ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (Bmat k).mulVecLin) : ℝ) :=
                fun V h1 h2 =>
          lt_of_lt_of_eq (hsimple V h1 h2)
            (Finset.sum_congr rfl fun k _ => by rw [hB_eq k])
        obtain ⟨C, hC⟩ := simple_brascampLieb_finite hN1 Bmat u hu hsurj_mat hscale hsimple_mat
        refine ⟨C, fun f hf => ?_⟩
        have h := hC f hf
        have hB_apply : ∀ k x, Bmat k *ᵥ x = B k x := fun k x => LinearMap.ext_iff.mp (hB_eq k) x
        simpa [hB_apply] using h
      · -- Non-simple datum: extract a proper nontrivial critical subspace `V` and induct on
        -- `n₁, n₂ < n' + 1`!
        push Not at hsimple
        obtain ⟨V, hV_bot, hV_top, hV_le⟩ := hsimple
        have hV_eq : (Module.finrank ℝ V : ℝ) =
            ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k)) : ℝ) :=
          le_antisymm (hsub V) hV_le
        let n₁ := Module.finrank ℝ V
        let n₂ := (n' + 1) - n₁
        have hn1_pos : 0 < n₁ := by
          by_contra h0
          have hn0 : Module.finrank ℝ V = 0 := by dsimp only [n₁] at h0; omega
          exact hV_bot (Submodule.finrank_eq_zero.mp hn0)
        have hn1_lt : n₁ < n' + 1 := by
          have hle : n₁ ≤ n' + 1 := by
            simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le V
          have hne : n₁ ≠ n' + 1 := fun heq => hV_top (Submodule.eq_top_of_finrank_eq
            (by simpa [Module.finrank_pi, Fintype.card_fin] using heq))
          omega
        have hn2_lt : n₂ < n' + 1 := by dsimp only [n₂]; omega
        let r₁ (k : Fin m) : ℕ := Module.finrank ℝ (V.map (B k))
        let r₂ (k : Fin m) : ℕ := r k - r₁ k
        have hr1_le : ∀ k, r₁ k ≤ r k := fun k => by
          simpa [Module.finrank_pi, Fintype.card_fin] using Submodule.finrank_le (V.map (B k))
        obtain ⟨e, J, hJ_pos, heV, heV_surj, he_int, _⟩ := exists_subspace_split_equiv V
        choose ek Jk hJk_pos heVk heVk_surj hek_int _ using
          fun k => exists_subspace_split_equiv (V.map (B k))
        -- Define block maps `B₁ : ℝ^{n₁} → ℝ^{r₁ k}`, `T : ℝ^{n₂} → ℝ^{r₁ k}`, `B₂ : ℝ^{n₂} → ℝ^{r₂
        -- k}`.
        let B₁ (k : Fin m) : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin (r₁ k) → ℝ) :=
          (LinearMap.fst ℝ _ _).comp (((ek k).symm.toLinearMap.comp ((B k).comp e.toLinearMap)).comp
            (LinearMap.inl ℝ _ _))
        let T (k : Fin m) : (Fin n₂ → ℝ) →ₗ[ℝ] (Fin (r₁ k) → ℝ) :=
          (LinearMap.fst ℝ _ _).comp (((ek k).symm.toLinearMap.comp ((B k).comp e.toLinearMap)).comp
            (LinearMap.inr ℝ _ _))
        let B₂ (k : Fin m) : (Fin n₂ → ℝ) →ₗ[ℝ] (Fin (r₂ k) → ℝ) :=
          (LinearMap.snd ℝ _ _).comp (((ek k).symm.toLinearMap.comp ((B k).comp e.toLinearMap)).comp
            (LinearMap.inr ℝ _ _))
        have hblock0 : ∀ (k : Fin m) (x₁ : Fin n₁ → ℝ),
            ((ek k).symm (B k (e (x₁, 0)))).2 = 0 := fun k x₁ => by
          obtain ⟨y₁, hy₁⟩ := heVk_surj k _ ⟨e (x₁, 0), heV x₁, rfl⟩
          rw [← hy₁, LinearEquiv.symm_apply_apply]
        have hB_decomp : ∀ (k : Fin m) (x₁ : Fin n₁ → ℝ) (x₂ : Fin n₂ → ℝ),
            (ek k).symm (B k (e (x₁, x₂))) = (B₁ k x₁ + T k x₂, B₂ k x₂) := fun k x₁ x₂ => by
          have hpair : (x₁, x₂) = (x₁, 0) + (0, x₂) := by ext <;> simp
          rw [hpair, map_add, map_add, map_add]
          ext a
          · rfl
          · simp [hblock0 k x₁, B₂]
        have hB1_surj : ∀ k, Function.Surjective (B₁ k) := fun k y₁ => by
          obtain ⟨v, hv, hBv⟩ := heVk k y₁
          obtain ⟨x₁, hx₁⟩ := heV_surj v hv
          refine ⟨x₁, ?_⟩
          have h1 : (ek k).symm (B k (e (x₁, 0))) = (y₁, 0) := by
            rw [hx₁, hBv, LinearEquiv.symm_apply_apply]
          exact congrArg Prod.fst h1
        have hB2_surj : ∀ k, Function.Surjective (B₂ k) := fun k y₂ => by
          obtain ⟨x, hx⟩ := hsurj k (ek k (0, y₂))
          rcases hpx : e.symm x with ⟨x₁, x₂⟩
          have hx_eq : x = e (x₁, x₂) := by rw [← hpx, LinearEquiv.apply_symm_apply]
          refine ⟨x₂, ?_⟩
          have h1 : (ek k).symm (B k (e (x₁, x₂))) = (0, y₂) := by
            rw [← hx_eq, hx, LinearEquiv.symm_apply_apply]
          rw [hB_decomp] at h1
          exact congrArg Prod.snd h1
        have hscale1 : (n₁ : ℝ) = ∑ k : Fin m, (r₁ k : ℝ) * u k := by
          rw [hV_eq]; refine Finset.sum_congr rfl fun k _ => mul_comm _ _
        have hscale2 : (n₂ : ℝ) = ∑ k : Fin m, (r₂ k : ℝ) * u k := by
          have hn2_cast : (n₂ : ℝ) = ((n' + 1 : ℕ) : ℝ) - (n₁ : ℝ) := by
            dsimp only [n₂]; rw [Nat.cast_sub hn1_lt.le]
          have hr2_cast : ∀ k, (r₂ k : ℝ) = (r k : ℝ) - (r₁ k : ℝ) := fun k => by
            dsimp only [r₂]; rw [Nat.cast_sub (hr1_le k)]
          rw [hn2_cast, hscale, hscale1]
          simp_rw [hr2_cast, sub_mul, Finset.sum_sub_distrib]
        -- Subspace condition for `(B₁, u)`: embed `S₁ ⊆ ℝ^{n₁}` into `V` via `x₁ ↦ e (x₁, 0)`.
        have hsub1 : ∀ S₁ : Submodule ℝ (Fin n₁ → ℝ),
            (Module.finrank ℝ S₁ : ℝ) ≤
              ∑ k : Fin m, u k * (Module.finrank ℝ (S₁.map (B₁ k)) : ℝ) := fun S₁ => by
          let ι₁ : (Fin n₁ → ℝ) →ₗ[ℝ] (Fin (n' + 1) → ℝ) :=
            e.toLinearMap.comp (LinearMap.inl ℝ _ _)
          have hι1_inj : Function.Injective ι₁ := fun a b h => by
            have := e.injective h; exact congrArg Prod.fst this
          let S : Submodule ℝ (Fin (n' + 1) → ℝ) := S₁.map ι₁
          have hS_dim : Module.finrank ℝ S = Module.finrank ℝ S₁ :=
            finrank_map_of_injective hι1_inj S₁
          have hBk_dim : ∀ k, Module.finrank ℝ (S.map (B k)) = Module.finrank ℝ (S₁.map (B₁ k)) :=
            fun k => by
              let ιk : (Fin (r₁ k) → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ) :=
                (ek k).toLinearMap.comp (LinearMap.inl ℝ _ _)
              have hιk_inj : Function.Injective ιk := fun a b h => by
                have := (ek k).injective h; exact congrArg Prod.fst this
              have hmap_eq : S.map (B k) = (S₁.map (B₁ k)).map ιk := by
                ext y
                simp only [S, Submodule.mem_map, ι₁, ιk, LinearMap.comp_apply, LinearMap.inl_apply]
                constructor
                · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩
                  refine ⟨B₁ k x₁, ⟨x₁, hx₁, rfl⟩, ?_⟩
                  have h1 := hB_decomp k x₁ 0
                  simp only [map_zero, add_zero] at h1
                  have h2 := congrArg (ek k) h1
                  simpa using h2.symm
                · rintro ⟨_, ⟨x₁, hx₁, rfl⟩, rfl⟩
                  refine ⟨e (x₁, 0), ⟨x₁, hx₁, rfl⟩, ?_⟩
                  have h1 := hB_decomp k x₁ 0
                  simp only [map_zero, add_zero] at h1
                  have h2 := congrArg (ek k) h1
                  simpa using h2
              rw [hmap_eq, finrank_map_of_injective hιk_inj]
          have h1 := hsub S
          rw [hS_dim] at h1
          simp_rw [hBk_dim] at h1
          exact h1
        -- Subspace condition for `(B₂, u)`: lift `S₂ ⊆ ℝ^{n₂}` to `S := V ⊔ S₂.map (x₂ ↦ e (0,
        -- x₂))`.
        have hsub2 : ∀ S₂ : Submodule ℝ (Fin n₂ → ℝ),
            (Module.finrank ℝ S₂ : ℝ) ≤
              ∑ k : Fin m, u k * (Module.finrank ℝ (S₂.map (B₂ k)) : ℝ) := fun S₂ => by
          let ι₂ : (Fin n₂ → ℝ) →ₗ[ℝ] (Fin (n' + 1) → ℝ) :=
            e.toLinearMap.comp (LinearMap.inr ℝ _ _)
          have hι2_inj : Function.Injective ι₂ := fun a b h => by
            have := e.injective h; exact congrArg Prod.snd this
          let S : Submodule ℝ (Fin (n' + 1) → ℝ) := V ⊔ S₂.map ι₂
          have hV_disj : V ⊓ S₂.map ι₂ = ⊥ := by
            rw [eq_bot_iff]
            rintro _ ⟨hxV, x₂, _, rfl⟩
            obtain ⟨x₁, hx₁⟩ := heV_surj (ι₂ x₂) hxV
            have h1 := e.injective hx₁
            have hx2 : x₂ = 0 := (congrArg Prod.snd h1).symm
            simp [ι₂, hx2]
          have hS_dim : Module.finrank ℝ S = n₁ + Module.finrank ℝ S₂ := by
            have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (S₂.map ι₂)
            rw [hV_disj, finrank_bot, add_zero, finrank_map_of_injective hι2_inj] at h1
            exact h1
          have hBk_dim : ∀ k, Module.finrank ℝ (S.map (B k)) =
              r₁ k + Module.finrank ℝ (S₂.map (B₂ k)) := fun k => by
            -- Under `(ek k).symm`, `S.map (B k)` corresponds to `⊤ × S₂.map (B₂ k)`!
            have hpre_eq : (S.map (B k)).map (ek k).symm.toLinearMap =
                (⊤ : Submodule ℝ (Fin (r₁ k) → ℝ)).prod (S₂.map (B₂ k)) := by
              ext ⟨y₁, y₂⟩
              simp only [Submodule.mem_map, Submodule.mem_prod, Submodule.mem_top, true_and]
              constructor
              · rintro ⟨_, ⟨x, hxS, rfl⟩, hy⟩
                obtain ⟨v, hvV, _, ⟨x₂, hx₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hxS
                obtain ⟨x₁, rfl⟩ := heV_surj v hvV
                have hpair : e (x₁, 0) + e (0, x₂) = e (x₁, x₂) := by
                  rw [← map_add]; congr 1; ext <;> simp
                change (ek k).symm (B k (e (x₁, 0) + e (0, x₂))) = (y₁, y₂) at hy
                rw [hpair, hB_decomp] at hy
                exact ⟨x₂, hx₂, congrArg Prod.snd hy⟩
              · rintro ⟨x₂, hx₂, rfl⟩
                obtain ⟨x₁, hx₁⟩ := hB1_surj k (y₁ - T k x₂)
                refine ⟨B k (e (x₁, x₂)), ⟨e (x₁, x₂), ?_, rfl⟩, ?_⟩
                · have hpair : e (x₁, x₂) = e (x₁, 0) + e (0, x₂) := by
                    rw [← map_add]; congr 1; ext <;> simp
                  rw [hpair]
                  exact Submodule.add_mem_sup (heV x₁) ⟨x₂, hx₂, rfl⟩
                · change (ek k).symm (B k (e (x₁, x₂))) = (y₁, B₂ k x₂)
                  rw [hB_decomp, hx₁, sub_add_cancel]
            let eprod : ↥((⊤ : Submodule ℝ (Fin (r₁ k) → ℝ)).prod (S₂.map (B₂ k))) ≃ₗ[ℝ]
                (Fin (r₁ k) → ℝ) × ↥(S₂.map (B₂ k)) :=
              { toFun := fun x => (x.1.1, ⟨x.1.2, x.2.2⟩)
                invFun := fun y => ⟨(y.1, y.2.1), trivial, y.2.2⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
            have h1 := finrank_map_of_injective (ek k).symm.injective (S.map (B k))
            rw [← h1, hpre_eq, eprod.finrank_eq, Module.finrank_prod, Module.finrank_pi,
              Fintype.card_fin]
          have h1 := hsub S
          rw [hS_dim, Nat.cast_add] at h1
          simp_rw [hBk_dim, Nat.cast_add, mul_add, Finset.sum_add_distrib] at h1
          linarith [hV_eq]
        -- Apply strong IH to `(B₁, u)` (`n₁ < n' + 1`) and `(B₂, u)` (`n₂ < n' + 1`).
        obtain ⟨C₁, hC₁⟩ := brascampLiebConst_lt_top_iff.mp
          (ih n₁ hn1_lt m r₁ B₁ u hu hB1_surj hscale1 hsub1)
        obtain ⟨C₂, hC₂⟩ := brascampLiebConst_lt_top_iff.mp
          (ih n₂ hn2_lt m r₂ B₂ u hu hB2_surj hscale2 hsub2)
        -- Combine `C₁` and `C₂` via Fubini + translation invariance!
        let CtotR : ℝ := J * (C₁ : ℝ) * (C₂ : ℝ) * ∏ k : Fin m, (Jk k)⁻¹ ^ (u k)
        have hCtot_nn : 0 ≤ CtotR :=
          mul_nonneg (mul_nonneg (mul_nonneg hJ_pos.le (NNReal.coe_nonneg _)) (NNReal.coe_nonneg _))
            (Finset.prod_nonneg fun k _ => Real.rpow_nonneg (inv_nonneg.mpr (hJk_pos k).le) _)
        let Ctot : ℝ≥0 := ⟨CtotR, hCtot_nn⟩
        refine ⟨Ctot, fun f hf => ?_⟩
        let g (k : Fin m) (p : (Fin (r₁ k) → ℝ) × (Fin (r₂ k) → ℝ)) : ℝ≥0 := f k (ek k p)
        have hg_meas : ∀ k, Measurable (g k) := fun k =>
          (hf k).comp (ek k).toLinearMap.continuous_of_finiteDimensional.measurable
        have hprod_meas : Measurable (fun x : Fin (n' + 1) → ℝ =>
            ∏ k : Fin m, ((f k (B k x) : ℝ≥0∞)) ^ (u k)) :=
          Finset.measurable_prod _ fun k _ =>
            ((ENNReal.continuous_coe.measurable.comp (hf k)).comp
              (B k).continuous_of_finiteDimensional.measurable).pow_const (u k)
        rw [he_int _ hprod_meas]
        have hrew_prod : ∀ p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ),
            ∏ k : Fin m, ((f k (B k (e p)) : ℝ≥0∞)) ^ (u k) =
              ∏ k : Fin m, ((g k (B₁ k p.1 + T k p.2, B₂ k p.2) : ℝ≥0∞)) ^ (u k) := fun ⟨x₁, x₂⟩ =>
          Finset.prod_congr rfl fun k _ => by
            dsimp only [g]
            rw [← hB_decomp k x₁ x₂, LinearEquiv.apply_symm_apply]
        simp_rw [hrew_prod]
        have hprod_p_meas : Measurable (fun p : (Fin n₁ → ℝ) × (Fin n₂ → ℝ) =>
            ∏ k : Fin m, ((g k (B₁ k p.1 + T k p.2, B₂ k p.2) : ℝ≥0∞)) ^ (u k)) :=
          Finset.measurable_prod _ fun k _ =>
            ((ENNReal.continuous_coe.measurable.comp (hg_meas k)).comp
              (((B₁ k).continuous_of_finiteDimensional.comp continuous_fst).add
                ((T k).continuous_of_finiteDimensional.comp continuous_snd) |>.prodMk
                ((B₂ k).continuous_of_finiteDimensional.comp
                  continuous_snd)).measurable).pow_const (u k)
        rw [Measure.volume_eq_prod, lintegral_prod_symm _ hprod_p_meas.aemeasurable]
        -- Inner integral over `x₁` via `hC₁` and translation invariance!
        let G (k : Fin m) (y₂ : Fin (r₂ k) → ℝ) : ℝ≥0∞ :=
          ∫⁻ y₁ : Fin (r₁ k) → ℝ, (g k (y₁, y₂) : ℝ≥0∞)
        have hG_meas : ∀ k, Measurable (G k) := fun k =>
          Measurable.lintegral_prod_left (ENNReal.continuous_coe.measurable.comp (hg_meas k))
        have hinner : ∀ x₂ : Fin n₂ → ℝ,
            ∫⁻ x₁ : Fin n₁ → ℝ, ∏ k : Fin m, ((g k (B₁ k x₁ + T k x₂, B₂ k x₂) : ℝ≥0∞)) ^ (u k) ≤
              (C₁ : ℝ≥0∞) * ∏ k : Fin m, (G k (B₂ k x₂)) ^ (u k) := fun x₂ => by
          let h (k : Fin m) (y₁ : Fin (r₁ k) → ℝ) : ℝ≥0 := g k (y₁ + T k x₂, B₂ k x₂)
          have hh_meas : ∀ k, Measurable (h k) := fun k =>
            (hg_meas k).comp ((measurable_id.add measurable_const).prodMk measurable_const)
          have h1 := hC₁ h hh_meas
          have htrans : ∀ k : Fin m, ∫⁻ y₁ : Fin (r₁ k) → ℝ, (h k y₁ : ℝ≥0∞) = G k (B₂ k x₂) :=
            fun k => lintegral_add_right_eq_self (fun y₁ => (g k (y₁, B₂ k x₂) : ℝ≥0∞)) (T k x₂)
          simp_rw [htrans] at h1
          exact h1
        have houter : ∫⁻ x₂ : Fin n₂ → ℝ, ((C₁ : ℝ≥0∞) * ∏ k : Fin m, (G k (B₂ k x₂)) ^ (u k)) ≤
            (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) * ∏ k : Fin m, (∫⁻ y₂ : Fin (r₂ k) → ℝ, G k y₂) ^ (u k) := by
          have hGprod_m : Measurable (fun x₂ : Fin n₂ → ℝ =>
              ∏ k : Fin m, (G k (B₂ k x₂)) ^ (u k)) :=
            Finset.measurable_prod _ fun k _ =>
              ((hG_meas k).comp (B₂ k).continuous_of_finiteDimensional.measurable).pow_const (u k)
          rw [lintegral_const_mul _ hGprod_m, mul_assoc]
          exact mul_le_mul' le_rfl (isBrascampLiebBound_ennreal hu hC₂ G hG_meas)
        have hG_int : ∀ k : Fin m,
            ∫⁻ y₂ : Fin (r₂ k) → ℝ, G k y₂ =
              ENNReal.ofReal (Jk k)⁻¹ * ∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞) := fun k => by
          have h1 := hek_int k (fun y => (f k y : ℝ≥0∞))
            (ENNReal.continuous_coe.measurable.comp (hf k))
          have h2 : ∫⁻ p : (Fin (r₁ k) → ℝ) × (Fin (r₂ k) → ℝ), (g k p : ℝ≥0∞) =
              ∫⁻ y₂ : Fin (r₂ k) → ℝ, G k y₂ := by
            have hgc_m : Measurable (fun p : (Fin (r₁ k) → ℝ) × (Fin (r₂ k) → ℝ) =>
                (g k p : ℝ≥0∞)) := ENNReal.continuous_coe.measurable.comp (hg_meas k)
            rw [Measure.volume_eq_prod, lintegral_prod_symm _ hgc_m.aemeasurable]
          rw [h2] at h1
          have hmul := congrArg (ENNReal.ofReal (Jk k)⁻¹ * ·) h1
          have hcancel : ENNReal.ofReal (Jk k)⁻¹ * ENNReal.ofReal (Jk k) = 1 := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (hJk_pos k).le),
              inv_mul_cancel₀ (ne_of_gt (hJk_pos k)), ENNReal.ofReal_one]
          rw [← mul_assoc, hcancel, one_mul] at hmul
          exact hmul.symm
        have hstep :=
          mul_le_mul' (le_refl (ENNReal.ofReal J)) ((lintegral_mono hinner).trans houter)
        simp_rw [hG_int, ENNReal.mul_rpow_of_nonneg _ _ (hu _), Finset.prod_mul_distrib] at hstep
        have hC_coe : (Ctot : ℝ≥0∞) =
            ENNReal.ofReal J * (C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) *
              ∏ k : Fin m, ENNReal.ofReal (Jk k)⁻¹ ^ (u k) := by
          have h1 : (Ctot : ℝ≥0∞) = ENNReal.ofReal CtotR :=
            (ENNReal.ofReal_eq_coe_nnreal hCtot_nn).symm
          rw [h1]
          dsimp only [CtotR]
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hJ_pos.le (NNReal.coe_nonneg _))
              (NNReal.coe_nonneg _)),
            ENNReal.ofReal_mul (mul_nonneg hJ_pos.le (NNReal.coe_nonneg _)),
            ENNReal.ofReal_mul hJ_pos.le,
            ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_prod_of_nonneg fun k _ =>
              Real.rpow_nonneg (inv_nonneg.mpr (hJk_pos k).le) _]
          congr 1
          refine Finset.prod_congr rfl fun k _ =>
            (ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hJk_pos k).le) (hu k)).symm
        calc ENNReal.ofReal J * ∫⁻ x₂, ∫⁻ x₁,
                ∏ k : Fin m, ((g k (B₁ k x₁ + T k x₂, B₂ k x₂) : ℝ≥0∞)) ^ (u k)
            ≤ ENNReal.ofReal J * ((C₁ : ℝ≥0∞) * (C₂ : ℝ≥0∞) *
                ((∏ k : Fin m, ENNReal.ofReal (Jk k)⁻¹ ^ (u k)) *
                  ∏ k : Fin m, (∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞)) ^ (u k))) := hstep
          _ = (Ctot : ℝ≥0∞) *
                ∏ k : Fin m, (∫⁻ y : Fin (r k) → ℝ, (f k y : ℝ≥0∞)) ^ (u k) := by
              rw [hC_coe]; ring

/-- **Theorem 4.3** (`thm:BCCT`, `main.tex:1114-1121`, Bennett–Carbery–Christ–Tao 2008):
given a BL-datum of surjective linear maps `B_k : ℝ^n → ℝ^{r_k}` and nonnegative reals
`u_k ≥ 0` (`k ∈ Fin m`), the Brascamp–Lieb constant `brascampLiebConst B u` is finite if and only
if `n = ∑_k r_k u_k` and `dim V ≤ ∑_k u_k dim(B_k V)` for every subspace `V ⊆ ℝ^n`. -/
theorem theorem_bcct {n m : ℕ} {r : Fin m → ℕ}
    (B : (k : Fin m) → (Fin n → ℝ) →ₗ[ℝ] (Fin (r k) → ℝ))
    (u : Fin m → ℝ)
    (hu : ∀ k, 0 ≤ u k)
    (hsurj : ∀ k, Function.Surjective (B k)) :
    brascampLiebConst B u < ⊤ ↔
      (n : ℝ) = ∑ k : Fin m, (r k : ℝ) * u k ∧
      ∀ V : Submodule ℝ (Fin n → ℝ),
        (Module.finrank ℝ V : ℝ) ≤
          ∑ k : Fin m, u k * (Module.finrank ℝ (V.map (B k)) : ℝ) :=
  ⟨bcct_necessity B u hu, fun ⟨hscale, hsub⟩ =>
    bcct_sufficiency n m r B u hu hsurj hscale hsub⟩

end BCCTSufficiency

end Papers.arxiv_2608_13972
