module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Romana Crucinio, Sahani
   Pathiraja, "Preservation of Log-Concavity and Convergence of Wasserstein-Fisher-Rao Gradient
   Flows", arXiv:2609.18118 (v1), https://arxiv.org/abs/2609.18118v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18118.LogConcaveDivergences

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Gradient

/-!
# Wasserstein and Fisher--Rao Dissipation Identities on Jeffreys' Divergence

This module formalizes the global Euclidean integration-by-parts identity for divergence vector
fields and the separate Wasserstein and Fisher--Rao Jeffreys' dissipation bounds from Section 4
(`\label{sec:convlogconc}`, Eqs. `(11)`–`(17)`, lines 523–552) of `arXiv:2609.18118v1`.

## Main declarations

- **Euclidean divergence integration by parts**:
  - `Papers.arxiv_2609_18118.integral_mul_divVectorField_eq_neg_integral_inner`: global
    integration by parts
    $\int \psi(x) (\nabla \cdot F)(x)\,dx = -\int \langle \nabla \psi(x), F(x) \rangle\,dx$ on a
    finite-dimensional real inner product space.
- **Wasserstein and Fisher--Rao Jeffreys' dissipation bounds**:
  - `Papers.arxiv_2609_18118.wasserstein_jeffreys_dissipation`: Eqs. `(11)`–`(14)`, showing
    $\int (\log(\rho / \pi) - \pi / \rho) f_{\mathrm{W}}(\rho)\,dx = -\mathcal{I}(\mu \| \pi) -
    \mathcal{I}(\pi \| \mu) \le -2\min(\alpha_\pi, \kappa) J(\mu, \pi) < -\alpha_\pi J(\mu, \pi)$.
  - `Papers.arxiv_2609_18118.fisherRao_jeffreys_dissipation`: Eqs. `(15)`–`(17)`, showing
    $-\int (\pi / \rho) f_{\mathrm{FR}}(\rho)\,dx = -J(\mu, \pi)$,
    $\int \log(\rho / \pi) f_{\mathrm{FR}}(\rho)\,dx = -\mathrm{Var}_\mu[\log(\rho / \rho_\pi)]
    \le 0$,
    and $\int (\log(\rho / \pi) - \pi / \rho) f_{\mathrm{FR}}(\rho)\,dx \le -J(\mu, \pi)$.

## Source correspondence

- `arxiv_LogConcave.tex` (`arXiv:2609.18118v1`):
  - Section 4 (`\label{prop:decayJexactWFR}`, lines 523–552, Eqs. `(11)`–`(17)`):
    `wasserstein_jeffreys_dissipation` and `fisherRao_jeffreys_dissipation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal InnerProductSpace Laplacian

namespace Papers.arxiv_2609_18118

section DivergenceIBP

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma exists_ae_point_norm_le_on_Ioc {f : ℝ → ℝ} (hf : Integrable f volume)
    {P : ℝ → Prop} (hP : ∀ᵐ t : ℝ, P t) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Set.Ioc a b, P t ∧ ‖f t‖ ≤ (∫ s in Set.Ioc a b, ‖f s‖ ∂volume) / (b - a) := by
  by_contra h
  push Not at h
  set M : ℝ := (∫ s in Set.Ioc a b, ‖f s‖ ∂volume) / (b - a)
  have h_ae_le : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), M ≤ ‖f t‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae (μ := volume) (s := Set.Ioc a b) hP] with t ht hPt
    exact (h t ht hPt).le
  have h1 : ∫ _ in Set.Ioc a b, M ∂volume ≤ ∫ s in Set.Ioc a b, ‖f s‖ ∂volume :=
    setIntegral_mono_ae_restrict (integrableOn_const (hs := by simp)) hf.norm.integrableOn h_ae_le
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)] at h1
  have hM_eq : (b - a) * M = ∫ s in Set.Ioc a b, ‖f s‖ ∂volume := by
    dsimp only [M]; field_simp [sub_ne_zero.mpr hab.ne']
  have h_eq_ae : (fun _ : ℝ ↦ M) =ᵐ[volume.restrict (Set.Ioc a b)] (fun s : ℝ ↦ ‖f s‖) := by
    rw [← integral_eq_iff_of_ae_le (integrableOn_const (hs := by simp))
      hf.norm.integrableOn h_ae_le]
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), hM_eq]
  have h_empty : (volume.restrict (Set.Ioc a b)) Set.univ = 0 := by
    have h_bad : ∀ᵐ t ∂(volume.restrict (Set.Ioc a b)), False := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (μ := volume) (s := Set.Ioc a b) hP, h_eq_ae] with t ht hPt heq
      exact absurd heq.symm (h t ht hPt).ne'
    have h_null := ae_iff.mp h_bad
    simpa only [not_false_eq_true, Set.ofPred_true] using h_null
  rw [Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h_empty
  linarith

/-- Global Euclidean integration by parts
$\int \psi(x) (\nabla \cdot F)(x)\,dx = -\int \langle \nabla \psi(x), F(x) \rangle\,dx$
for $C^1$ scalar fields $\psi : E \to \mathbb{R}$ and vector fields $F : E \to E$ on a
finite-dimensional real inner product space. -/
theorem integral_mul_divVectorField_eq_neg_integral_inner
    {ψ : E → ℝ} {F : E → E} (hψ : ContDiff ℝ 1 ψ) (hF : ContDiff ℝ 1 F)
    (h_int1 : Integrable (fun x : E ↦ ψ x * divVectorField F x) volume)
    (h_int2 : Integrable (fun x : E ↦ inner ℝ (∇ ψ x) (F x)) volume)
    (h_env : Integrable (fun x : E ↦ ψ x * ‖F x‖) volume) :
    ∫ x : E, ψ x * divVectorField F x ∂volume =
      -∫ x : E, inner ℝ (∇ ψ x) (F x) ∂volume := by
  rw [eq_neg_iff_add_eq_zero, ← integral_add h_int1 h_int2]
  by_cases hdim : Module.finrank ℝ E = 0
  · have hsub : Subsingleton E := Module.finrank_zero_iff.mp hdim
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    have hgr : ∇ ψ x = 0 := @Subsingleton.elim E hsub _ 0
    have htr : divVectorField F x = 0 := by
      have b0 : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E := stdOrthonormalBasis ℝ E
      rw [divVectorField_def, LinearMap.trace_eq_matrix_trace ℝ b0.toBasis]
      simp [Matrix.trace, hdim]
    dsimp only [Pi.add_apply, Pi.zero_apply]
    rw [htr, hgr]
    simp
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hdim
    let b : OrthonormalBasis (Fin (n + 1)) ℝ E := (stdOrthonormalBasis ℝ E).reindex (finCongr hn)
    let eL : E ≃L[ℝ] (Fin (n + 1) → ℝ) :=
      b.repr.toContinuousLinearEquiv.trans
        (WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv
    let e : E ≃ᵐ (Fin (n + 1) → ℝ) := eL.toHomeomorph.toMeasurableEquiv
    have he_mp : MeasurePreserving e volume volume := by
      have h1 : MeasurePreserving b.repr volume volume := b.measurePreserving_repr
      let eLp : (Fin (n + 1) → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin (n + 1)) :=
        ((WithLp.linearEquiv 2 ℝ (Fin (n + 1) → ℝ)).toContinuousLinearEquiv.toHomeomorph
          |>.toMeasurableEquiv).symm
      have h2 :
          MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)
            volume volume :=
        MeasureTheory.MeasurePreserving.symm eLp (PiLp.volume_preserving_toLp (Fin (n + 1)))
      exact h2.comp h1
    let G : E → Fin (n + 1) → ℝ := fun x i ↦ ψ x * inner ℝ (F x) (b i)
    let G' : E → E →L[ℝ] Fin (n + 1) → ℝ := fun x ↦
      ContinuousLinearMap.pi fun i ↦
        (inner ℝ (F x) (b i)) • fderiv ℝ ψ x +
          (ψ x) • ((InnerProductSpace.toDual ℝ E (b i)).comp (fderiv ℝ F x))
    have hG_fd (x : E) : HasFDerivAt G (G' x) x := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) x :=
        (hψ.differentiable one_ne_zero x).hasFDerivAt
      have h2 : HasFDerivAt (fun y : E ↦ inner ℝ (F y) (b i))
          ((InnerProductSpace.toDual ℝ E (b i)).comp (fderiv ℝ F x)) x := by
        have hd : HasFDerivAt (fun y : E ↦ inner ℝ (b i) (F y))
            ((InnerProductSpace.toDual ℝ E (b i)).comp (fderiv ℝ F x)) x :=
          (InnerProductSpace.toDual ℝ E (b i)).hasFDerivAt.comp x
            (hF.differentiable one_ne_zero x).hasFDerivAt
        simpa [real_inner_comm] using hd
      simpa [G, G', Pi.mul_def, mul_comm, add_comm] using h1.mul h2
    have heL_symm (i : Fin (n + 1)) : eL.symm (Pi.single i 1) = b i := by
      apply b.repr.injective
      ext j
      simp [eL, OrthonormalBasis.repr_self, PiLp.single_apply]
    have hdiv_eq (x : E) :
        (∑ i : Fin (n + 1), (G' x (eL.symm (Pi.single i 1))) i) =
          ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x) := by
      simp_rw [heL_symm]
      have hterm (i : Fin (n + 1)) :
          (G' x (b i)) i =
            ψ x * inner ℝ (b i) (fderiv ℝ F x (b i)) +
              inner ℝ (∇ ψ x) (b i) * inner ℝ (b i) (F x) := by
        have hgr : inner ℝ (∇ ψ x) (b i) = fderiv ℝ ψ x (b i) :=
          InnerProductSpace.toDual_symm_apply
        simp only [G', ContinuousLinearMap.pi_apply, add_apply, smul_apply,
          ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
          hgr, real_inner_comm (F x) (b i)]
        ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      · congr 1
        rw [divVectorField_def, LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
        simp [Matrix.trace, LinearMap.toMatrix_apply, b.repr_apply_apply]
      · exact b.sum_inner_mul_inner (∇ ψ x) (F x)
    have h_env_pi :
        Integrable (fun y : Fin (n + 1) → ℝ ↦ |ψ (e.symm y)| * ‖F (e.symm y)‖) volume := by
      have h1 : Integrable (fun x : E ↦ |ψ x| * ‖F x‖) volume :=
        h_env.norm.congr (ae_of_all _ fun x ↦ by
          dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_norm])
      exact (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr h1
    have h_fubini (i : Fin (n + 1)) :
        Integrable (fun p : ℝ × (Fin n → ℝ) ↦
          |ψ (e.symm (Fin.insertNth i p.1 p.2))| *
            ‖F (e.symm (Fin.insertNth i p.1 p.2))‖) volume := by
      let equiv_i := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
      have h2 := (hmp.symm.integrable_comp_emb equiv_i.symm.measurableEmbedding).mpr h_env_pi
      refine h2.congr (ae_of_all _ fun p ↦ ?_)
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hslice (i : Fin (n + 1)) :
        Integrable (fun t : ℝ ↦
          ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
            ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume) volume :=
      (h_fubini i).integral_prod_left
    have hslice_ae (i : Fin (n + 1)) :
        ∀ᵐ t : ℝ, Integrable (fun z : Fin n → ℝ ↦
          |ψ (e.symm (Fin.insertNth i t z))| *
            ‖F (e.symm (Fin.insertNth i t z))‖) volume :=
      (h_fubini i).prod_right_ae
    have hex_pts (k : ℕ) (i : Fin (n + 1)) :
        ∃ a_ki b_ki : ℝ,
          a_ki ∈ Set.Ioc (-((k : ℝ) + 2)) (-((k : ℝ) + 1)) ∧
          b_ki ∈ Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2) ∧
          Integrable (fun z : Fin n → ℝ ↦
            |ψ (e.symm (Fin.insertNth i a_ki z))| *
              ‖F (e.symm (Fin.insertNth i a_ki z))‖) volume ∧
          Integrable (fun z : Fin n → ℝ ↦
            |ψ (e.symm (Fin.insertNth i b_ki z))| *
              ‖F (e.symm (Fin.insertNth i b_ki z))‖) volume ∧
          (∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i a_ki z))| *
            ‖F (e.symm (Fin.insertNth i a_ki z))‖ ∂volume) ≤
            ∫ t in Set.Ioc (-((k : ℝ) + 2)) (-((k : ℝ) + 1)),
              ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume ∧
          (∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i b_ki z))| *
            ‖F (e.symm (Fin.insertNth i b_ki z))‖ ∂volume) ≤
            ∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2),
              ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume := by
      obtain ⟨a_ki, ha_mem, ha_int, ha_le⟩ := exists_ae_point_norm_le_on_Ioc (hslice i)
        (hslice_ae i) (by linarith : -((k : ℝ) + 2) < -((k : ℝ) + 1))
      obtain ⟨b_ki, hb_mem, hb_int, hb_le⟩ := exists_ae_point_norm_le_on_Ioc (hslice i)
        (hslice_ae i) (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2)
      have ha_nn (t : ℝ) : 0 ≤ ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
          ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume :=
        integral_nonneg fun _ ↦ by positivity
      simp_rw [Real.norm_of_nonneg (ha_nn _)] at ha_le hb_le
      rw [sub_neg_eq_add, show -((k : ℝ) + 1) + ((k : ℝ) + 2) = 1 by ring, div_one] at ha_le
      rw [show (k : ℝ) + 2 - ((k : ℝ) + 1) = 1 by ring, div_one] at hb_le
      exact ⟨a_ki, b_ki, ha_mem, hb_mem, ha_int, hb_int, ha_le, hb_le⟩
    choose a_seq b_seq ha_mem hb_mem ha_int hb_int ha_bound hb_bound using hex_pts
    let S_box (k : ℕ) : Set E := e ⁻¹' Set.Icc (a_seq k) (b_seq k)
    have hS_meas (k : ℕ) : MeasurableSet (S_box k) :=
      e.measurableSet_preimage.mpr measurableSet_Icc
    let B_rhs (k : ℕ) : ℝ :=
      ∑ i : Fin (n + 1),
        ((∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2),
            ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
              ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume) +
         (∫ t in Set.Ioc (-((k : ℝ) + 2)) (-((k : ℝ) + 1)),
            ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
              ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume))
    have h_box_bound (k : ℕ) :
        ‖∫ x in S_box k, (ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)) ∂volume‖ ≤
          B_rhs k := by
      have hab_le (i : Fin (n + 1)) : a_seq k i ≤ b_seq k i := by
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        linarith [(ha_mem k i).2, (hb_mem k i).1]
      let f_coord : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ := fun y ↦ G (eL.symm y)
      let f'_coord : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ :=
        fun y ↦ (G' (eL.symm y)).comp eL.symm.toContinuousLinearMap
      have hf_fd (y : Fin (n + 1) → ℝ) : HasFDerivAt f_coord (f'_coord y) y :=
        (hG_fd (eL.symm y)).comp y eL.symm.hasFDerivAt
      have h_int_coord : IntegrableOn
          (fun y : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), (f'_coord y) (Pi.single i 1) i)
          (Set.Icc (a_seq k) (b_seq k)) volume := by
        have h_all : Integrable
            (fun y : Fin (n + 1) → ℝ ↦ ∑ i : Fin (n + 1), (f'_coord y) (Pi.single i 1) i)
            volume := by
          have h1 :
              Integrable (fun x : E ↦ ∑ i : Fin (n + 1), (G' x (eL.symm (Pi.single i 1))) i)
                volume :=
            (h_int1.add h_int2).congr (ae_of_all _ fun x ↦ (hdiv_eq x).symm)
          exact (he_mp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr h1
        exact h_all.integrableOn
      have hdiv_thm := MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable
        (a_seq k) (b_seq k) hab_le f_coord f'_coord ∅ Set.countable_empty
        (fun y _ ↦ (hf_fd y).continuousAt.continuousWithinAt)
        (fun y _ ↦ hf_fd y) h_int_coord
      have hrew :
          ∫ x in S_box k, (ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)) ∂volume =
            ∫ y in Set.Icc (a_seq k) (b_seq k),
              ∑ i : Fin (n + 1), (f'_coord y) (Pi.single i 1) i ∂volume := by
        have h_pull : ∫ x in S_box k,
            (ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)) ∂volume =
            ∫ x in e ⁻¹' Set.Icc (a_seq k) (b_seq k),
              (∑ i : Fin (n + 1), (f'_coord (e x)) (Pi.single i 1) i) ∂volume :=
          setIntegral_congr_fun (hS_meas k) fun x _ ↦ by
            have he_eq : e x = eL x := rfl
            simp [f'_coord, he_eq, hdiv_eq x]
        rw [h_pull, ← he_mp.setIntegral_preimage_emb e.measurableEmbedding]
      rw [hrew, hdiv_thm]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      have hface_le {t : ℝ} (ht_int : Integrable (fun z : Fin n → ℝ ↦
          |ψ (e.symm (Fin.insertNth i t z))| * ‖F (e.symm (Fin.insertNth i t z))‖) volume) :
          ‖∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
            f_coord (Fin.insertNth i t z) i ∂volume‖ ≤
          ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
            ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume := by
        have h_ins_cont :
            Continuous (fun z : Fin n → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i t z) := by
          let L0 : (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
            { toFun := fun z ↦ Fin.insertNth (α := fun _ ↦ ℝ) i 0 z
              map_add' := fun z1 z2 ↦ by
                ext j; refine Fin.succAboveCases i ?_ ?_ j <;> simp
              map_smul' := fun r z ↦ by
                ext j; refine Fin.succAboveCases i ?_ ?_ j <;> simp }
          have heq : (fun z : Fin n → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i t z) =
              fun z : Fin n → ℝ ↦ Fin.insertNth (α := fun _ ↦ ℝ) i t 0 + L0 z := by
            ext z j; refine Fin.succAboveCases i ?_ ?_ j <;> simp [L0]
          rw [heq]
          exact continuous_const.add (LinearMap.continuous_of_finiteDimensional L0)
        have h_pt_bound (z : Fin n → ℝ) :
            ‖f_coord (Fin.insertNth i t z) i‖ ≤
              |ψ (e.symm (Fin.insertNth i t z))| * ‖F (e.symm (Fin.insertNth i t z))‖ := by
          have he_symm_eq : eL.symm (Fin.insertNth i t z) = e.symm (Fin.insertNth i t z) := rfl
          dsimp only [f_coord, G]
          rw [he_symm_eq, Real.norm_eq_abs, abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc |inner ℝ (F (e.symm (Fin.insertNth i t z))) (b i)|
              ≤ ‖F (e.symm (Fin.insertNth i t z))‖ * ‖b i‖ := abs_real_inner_le_norm _ _
            _ = ‖F (e.symm (Fin.insertNth i t z))‖ := by rw [b.norm_eq_one i, mul_one]
        have h_lhs_int :
            Integrable (fun z : Fin n → ℝ ↦ ‖f_coord (Fin.insertNth i t z) i‖) volume := by
          have hcont : Continuous (fun z : Fin n → ℝ ↦ ‖f_coord (Fin.insertNth i t z) i‖) :=
            ((hψ.continuous.comp (eL.symm.continuous.comp h_ins_cont)).mul
              ((hF.continuous.comp (eL.symm.continuous.comp h_ins_cont)).inner
                continuous_const)).norm
          exact ht_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ by
            rw [Real.norm_of_nonneg (norm_nonneg _)]; exact h_pt_bound z)
        calc ‖∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
                f_coord (Fin.insertNth i t z) i ∂volume‖
            ≤ ∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
                ‖f_coord (Fin.insertNth i t z) i‖ ∂volume :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
                |ψ (e.symm (Fin.insertNth i t z))| *
                  ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume :=
              setIntegral_mono_on h_lhs_int.integrableOn ht_int.integrableOn
                measurableSet_Icc fun z _ ↦ h_pt_bound z
          _ ≤ ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume :=
              setIntegral_le_integral ht_int (ae_of_all _ fun _ ↦ by positivity)
      calc ‖(∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
              f_coord (Fin.insertNth i (b_seq k i) z) i ∂volume) -
            ∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
              f_coord (Fin.insertNth i (a_seq k i) z) i ∂volume‖
          ≤ ‖∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
              f_coord (Fin.insertNth i (b_seq k i) z) i ∂volume‖ +
            ‖∫ z in Set.Icc (a_seq k ∘ i.succAbove) (b_seq k ∘ i.succAbove),
              f_coord (Fin.insertNth i (a_seq k i) z) i ∂volume‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add
            ((hface_le (hb_int k i)).trans (hb_bound k i))
            ((hface_le (ha_int k i)).trans (ha_bound k i))
    have h_lhs_tendsto :
        Tendsto (fun k : ℕ ↦
          ∫ x in S_box k, (ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)) ∂volume)
          atTop
          (𝓝 (∫ x : E,
            (ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)) ∂volume)) := by
      simp_rw [← integral_indicator (hS_meas _)]
      refine tendsto_integral_of_dominated_convergence
        (fun x : E ↦ ‖ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)‖)
        (fun k ↦ ((h_int1.add h_int2).aestronglyMeasurable.indicator (hS_meas k)))
        (h_int1.add h_int2).norm
        (fun k ↦ ae_of_all _ fun x ↦ norm_indicator_le_norm_self _ _)
        (ae_of_all _ fun x ↦ ?_)
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨K₀, hK₀⟩ := exists_nat_ge (Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        fun i : Fin (n + 1) ↦ |e x i|)
      filter_upwards [eventually_ge_atTop K₀] with k hk
      have hx_mem : x ∈ S_box k := by
        rw [mem_preimage, Set.mem_Icc]
        refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
        · have hi1 : |e x i| ≤ (k : ℝ) :=
            (Finset.le_sup' (fun j : Fin (n + 1) ↦ |e x j|) (Finset.mem_univ i)).trans
              (hK₀.trans (Nat.cast_le.mpr hk))
          have ha2 : a_seq k i ≤ -((k : ℝ) + 1) := (ha_mem k i).2
          linarith [(abs_le.mp hi1).1]
        · have hi1 : |e x i| ≤ (k : ℝ) :=
            (Finset.le_sup' (fun j : Fin (n + 1) ↦ |e x j|) (Finset.mem_univ i)).trans
              (hK₀.trans (Nat.cast_le.mpr hk))
          have hb1 : (k : ℝ) + 1 < b_seq k i := (hb_mem k i).1
          linarith [(abs_le.mp hi1).2]
      simp [hx_mem]
    have h_rhs_tendsto : Tendsto B_rhs atTop (𝓝 0) := by
      have h_each (i : Fin (n + 1)) :
          Tendsto (fun k : ℕ ↦
            (∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2),
              ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume) +
            (∫ t in Set.Ioc (-((k : ℝ) + 2)) (-((k : ℝ) + 1)),
              ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume)) atTop (𝓝 0) := by
        have h_pos : Tendsto (fun k : ℕ ↦
            ∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2),
              ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume) atTop (𝓝 0) := by
          simp_rw [← integral_indicator measurableSet_Ioc]
          simpa using tendsto_integral_of_dominated_convergence
            (f := fun _ : ℝ ↦ (0 : ℝ))
            (fun t : ℝ ↦ ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
              ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume)
            (fun k ↦ (hslice i).aestronglyMeasurable.indicator measurableSet_Ioc)
            (hslice i)
            (fun k ↦ ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
                integral_nonneg fun _ ↦ by positivity) t)]
              exact Set.indicator_le_self'
                (s := Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2))
                (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) t)
            (ae_of_all _ fun t ↦ by
              refine tendsto_const_nhds.congr' ?_
              obtain ⟨K₀, hK₀⟩ := exists_nat_ge |t|
              filter_upwards [eventually_ge_atTop K₀] with k hk
              have hnot : t ∉ Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2) := by
                rw [Set.mem_Ioc, not_and_or]; left
                linarith [(abs_le.mp (hK₀.trans (Nat.cast_le.mpr hk))).2]
              simp [hnot])
        have h_neg : Tendsto (fun k : ℕ ↦
            ∫ t in Set.Ioc (-((k : ℝ) + 2)) (-((k : ℝ) + 1)),
              ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume) atTop (𝓝 0) := by
          simp_rw [← integral_indicator measurableSet_Ioc]
          simpa using tendsto_integral_of_dominated_convergence
            (f := fun _ : ℝ ↦ (0 : ℝ))
            (fun t : ℝ ↦ ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
              ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume)
            (fun k ↦ (hslice i).aestronglyMeasurable.indicator measurableSet_Ioc)
            (hslice i)
            (fun k ↦ ae_of_all _ fun t ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg (fun _ _ ↦
                integral_nonneg fun _ ↦ by positivity) t)]
              exact Set.indicator_le_self'
                (fun _ _ ↦ integral_nonneg fun _ ↦ by positivity) t)
            (ae_of_all _ fun t ↦ by
              refine tendsto_const_nhds.congr' ?_
              obtain ⟨K₀, hK₀⟩ := exists_nat_ge |t|
              filter_upwards [eventually_ge_atTop K₀] with k hk
              have hnot : t ∉ Set.Ioc (-2 + -(k : ℝ)) (-1 + -(k : ℝ)) := by
                rw [Set.mem_Ioc, not_and_or]; right
                linarith [(abs_le.mp (hK₀.trans (Nat.cast_le.mpr hk))).1]
              exact (Set.indicator_of_notMem hnot _).symm)
        simpa using h_pos.add h_neg
      have h_sum_zero (s : Finset (Fin (n + 1))) :
          Tendsto (fun k : ℕ ↦ ∑ i ∈ s,
            ((∫ t in Set.Ioc ((k : ℝ) + 1) ((k : ℝ) + 2),
                ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                  ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume) +
             (∫ t in Set.Ioc (-((k : ℝ) + 2)) (-((k : ℝ) + 1)),
                ∫ z : Fin n → ℝ, |ψ (e.symm (Fin.insertNth i t z))| *
                  ‖F (e.symm (Fin.insertNth i t z))‖ ∂volume))) atTop (𝓝 0) := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa using (h_each a).add ih
      exact h_sum_zero Finset.univ
    have hnorm0 :
        ‖∫ x : E, (ψ x * divVectorField F x + inner ℝ (∇ ψ x) (F x)) ∂volume‖ ≤ 0 :=
      le_of_tendsto_of_tendsto' h_lhs_tendsto.norm h_rhs_tendsto h_box_bound
    exact norm_le_zero_iff.mp hnorm0

end DivergenceIBP

section DissipationIdentities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Gradient identity $\nabla \log(\rho_U / \rho_{V_\pi}) = \nabla V_\pi - \nabla U$ for $C^2$
strongly convex potentials $U$ and $V_\pi$. -/
theorem grad_log_density_div_eq {U V_π : E → ℝ} {κ_U α_π : ℝ}
    (hκ_U : 0 < κ_U) (hU : StrongConvexOn Set.univ κ_U U) (hUc2 : ContDiff ℝ 2 U)
    (hα_π : 0 < α_π) (hV_π : StrongConvexOn Set.univ α_π V_π) (hV_π_c2 : ContDiff ℝ 2 V_π)
    (x : E) :
    ∇ (fun z ↦ Real.log (logConcaveDensity U z / logConcaveDensity V_π z)) x = ∇ V_π x - ∇ U x := by
  have hZU : 0 < logConcavePartition U := hU.logConcavePartition_pos hκ_U
  have hZπ : 0 < logConcavePartition V_π := hV_π.logConcavePartition_pos hα_π
  have heq : (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V_π z)) =
      fun z : E ↦ (V_π z - U z) + Real.log (logConcavePartition V_π / logConcavePartition U) := by
    ext z
    rw [logConcaveDensity_apply, logConcaveDensity_apply]
    have hdiv : ((logConcavePartition U)⁻¹ * Real.exp (-U z)) /
        ((logConcavePartition V_π)⁻¹ * Real.exp (-V_π z)) =
        Real.exp (V_π z - U z) * (logConcavePartition V_π / logConcavePartition U) := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_neg]; field_simp [hZU.ne', hZπ.ne']
    rw [hdiv, Real.log_mul (Real.exp_pos _).ne' (div_pos hZπ hZU).ne', Real.log_exp]
  have hfd : fderiv ℝ (fun z : E ↦ Real.log (logConcaveDensity U z / logConcaveDensity V_π z)) x =
      fderiv ℝ (fun z : E ↦ V_π z - U z) x := by
    rw [heq]; exact fderiv_add_const _
  change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ _ x) = _
  rw [hfd]
  exact TauCeti.gradient_sub (hV_π_c2.differentiable (by norm_num) x)
    (hUc2.differentiable (by norm_num) x)

/-- **Wasserstein dissipation on Jeffreys' divergence** (Eqs. `(11)`–`(14)`, lines 523–539):
for $\alpha_\pi$-strongly log-concave $L_\pi$-smooth $\pi \propto e^{-V_\pi}$ and
$\kappa$-strongly log-concave $L_U$-smooth $\mu \propto e^{-U}$,
$$\int \Bigl(\log\frac{\rho}{\rho_\pi} - \frac{\rho_\pi}{\rho}\Bigr) f_{\mathrm{W}}(\rho)\,dx =
-\mathcal{I}(\mu \| \pi) - \mathcal{I}(\pi \| \mu) \le -2\min(\alpha_\pi, \kappa) J(\mu, \pi),$$
and when $\kappa > \alpha_\pi / 2$ this is bounded above by $-\alpha_\pi J(\mu, \pi)$ (strictly when
$J(\mu, \pi) > 0$). -/
theorem wasserstein_jeffreys_dissipation {U V_π : E → ℝ} {κ L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    (∫ x : E,
      (Real.log (logConcaveDensity U x / logConcaveDensity V_π x) -
        logConcaveDensity V_π x / logConcaveDensity U x) *
        wassersteinFlowOp V_π (logConcaveDensity U) x ∂volume =
      -relativeFisherInfo (logConcaveMeasure U) (logConcaveDensity U) (logConcaveDensity V_π) -
        relativeFisherInfo (logConcaveMeasure V_π) (logConcaveDensity V_π)
          (logConcaveDensity U)) ∧
    (-relativeFisherInfo (logConcaveMeasure U) (logConcaveDensity U) (logConcaveDensity V_π) -
        relativeFisherInfo (logConcaveMeasure V_π) (logConcaveDensity V_π)
          (logConcaveDensity U) ≤
      -2 * min α_π κ *
        (InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal) ∧
    (α_π / 2 < κ →
      -relativeFisherInfo (logConcaveMeasure U) (logConcaveDensity U) (logConcaveDensity V_π) -
          relativeFisherInfo (logConcaveMeasure V_π) (logConcaveDensity V_π)
            (logConcaveDensity U) ≤
        -α_π *
          (InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal) ∧
    (α_π / 2 < κ →
      0 < (InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal →
      -relativeFisherInfo (logConcaveMeasure U) (logConcaveDensity U) (logConcaveDensity V_π) -
          relativeFisherInfo (logConcaveMeasure V_π) (logConcaveDensity V_π)
            (logConcaveDensity U) <
        -α_π *
          (InformationTheory.jeffreysDiv
            (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal) := by
  have hκ : 0 < κ := hU.1
  have hUc2 : ContDiff ℝ 2 U := hU.2.2.1
  have hU_sc : StrongConvexOn Set.univ κ U := hU.2.2.2.1
  have hα_π : 0 < α_π := hV_π.1
  have hV_π_c2 : ContDiff ℝ 2 V_π := hV_π.2.2.1
  have hV_sc : StrongConvexOn Set.univ α_π V_π := hV_π.2.2.2.1
  have h_fish1 := hU.integrable_norm_grad_log_density_div_sq hV_π
  have h_fish2 := hV_π.integrable_norm_grad_log_density_div_sq hU
  have h_ibp1 := hU.integrable_psi_mul_wassersteinFlowOp hV_π
  have h_ibp2 := hU.integrable_psi_mul_norm_wassersteinFlux hV_π
  let μ : Measure E := logConcaveMeasure U
  let μ_π : Measure E := logConcaveMeasure V_π
  let ρ : E → ℝ := logConcaveDensity U
  let ρ_π : E → ℝ := logConcaveDensity V_π
  let φ : E → ℝ := fun x ↦ Real.log (ρ x / ρ_π x)
  let ψ : E → ℝ := fun x ↦ φ x - ρ_π x / ρ x
  let F : E → E := fun y ↦ ρ y • ∇ (fun z ↦ Real.log (ρ z) + V_π z) y
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_log_density_div hκ hU_sc hUc2 hα_π hV_sc hV_π_c2
  have hρ_c2 : ContDiff ℝ 2 ρ := by
    have hρ_eq : ρ = fun x ↦ (logConcavePartition U)⁻¹ * Real.exp (-U x) :=
      funext fun x ↦ logConcaveDensity_apply U x
    exact hρ_eq ▸ contDiff_const.mul (hUc2.neg.exp)
  have hρ_π_c2 : ContDiff ℝ 2 ρ_π := by
    have hρ_π_eq : ρ_π = fun x ↦ (logConcavePartition V_π)⁻¹ * Real.exp (-V_π x) :=
      funext fun x ↦ logConcaveDensity_apply V_π x
    exact hρ_π_eq ▸ contDiff_const.mul (hV_π_c2.neg.exp)
  have hψ_c1 : ContDiff ℝ 1 ψ :=
    (hφ_c2.of_le (by decide)).sub
      ((hρ_π_c2.of_le (by decide)).div (hρ_c2.of_le (by decide))
        fun x ↦ (hU_sc.logConcaveDensity_pos hκ x).ne')
  have hgrad_add : ∀ y : E, ∇ (fun z ↦ Real.log (ρ z) + V_π z) y = ∇ V_π y - ∇ U y :=
    grad_log_density_add_eq hκ hU_sc hUc2 hα_π hV_sc hV_π_c2
  have hgrad_φ : ∀ y : E, ∇ φ y = ∇ V_π y - ∇ U y :=
    grad_log_density_div_eq hκ hU_sc hUc2 hα_π hV_sc hV_π_c2
  have hF_c1 : ContDiff ℝ 1 F := by
    have hF_eq : F = fun y : E ↦ ρ y • (∇ V_π y - ∇ U y) := by
      ext y; dsimp only [F]; rw [hgrad_add y]
    rw [hF_eq]
    exact (hρ_c2.of_le (by decide)).smul
      ((hV_π_c2.gradient_right (by norm_num)).sub (hUc2.gradient_right (by norm_num)))
  have h_grad_ψ (x : E) : ∇ ψ x = (1 + ρ_π x / ρ x) • ∇ φ x := by
    have h_ratio : (fun y : E ↦ ρ_π y / ρ y) = fun y : E ↦ Real.exp (-φ y) := by
      ext y
      dsimp only [φ]
      rw [Real.exp_neg, Real.exp_log (div_pos (hU_sc.logConcaveDensity_pos hκ y)
        (hV_sc.logConcaveDensity_pos hα_π y)), inv_div]
    have hfd_φ : HasFDerivAt φ (fderiv ℝ φ x) x :=
      ((hφ_c2.of_le (by decide)).differentiable one_ne_zero x).hasFDerivAt
    have hfd_exp : HasFDerivAt (fun y : E ↦ Real.exp (-φ y))
        ((-Real.exp (-φ x)) • fderiv ℝ φ x) x := by
      convert hfd_φ.neg.exp using 1
      ext v
      simp
    have hfd_ψ : HasFDerivAt ψ ((1 + ρ_π x / ρ x) • fderiv ℝ φ x) x := by
      have h1 : ψ = fun y : E ↦ φ y - Real.exp (-φ y) := by
        ext y; dsimp only [ψ]; rw [congrFun h_ratio y]
      rw [h1]
      convert hfd_φ.sub hfd_exp using 1
      ext v
      have hexp_eq : Real.exp (-φ x) = ρ_π x / ρ x := by
        simp [congrFun h_ratio x]
      simp [hexp_eq]; ring
    change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ψ x) =
      (1 + ρ_π x / ρ x) • (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
    rw [hfd_ψ.fderiv, map_smul]
  have h_inner_eq (x : E) :
      inner ℝ (∇ ψ x) (F x) =
        ‖∇ φ x‖ ^ 2 * ρ x +
          ‖∇ (fun y : E ↦ Real.log (ρ_π y / ρ y)) x‖ ^ 2 * ρ_π x := by
    have hρ_pos : 0 < ρ x := hU_sc.logConcaveDensity_pos hκ x
    have h_inv_grad :
        ∇ (fun y : E ↦ Real.log (ρ_π y / ρ y)) x = -∇ φ x := by
      have h_eq : (fun y : E ↦ Real.log (ρ_π y / ρ y)) = -φ := by
        ext y; dsimp only [φ, Pi.neg_apply]
        rw [show ρ_π y / ρ y = (ρ y / ρ_π y)⁻¹ from (inv_div _ _).symm, Real.log_inv]
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ _ x) =
        -(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ x)
      rw [h_eq, fderiv_neg, map_neg]
    dsimp only [F]
    rw [h_grad_ψ x, hgrad_add x, ← hgrad_φ x, h_inv_grad, norm_neg, inner_smul_left,
      inner_smul_right, real_inner_self_eq_norm_sq, conj_trivial]
    field_simp [hρ_pos.ne']
  have h_int_rhs1 : Integrable (fun x : E ↦ ‖∇ φ x‖ ^ 2 * ρ x) volume := by
    rw [logConcaveMeasure_def U, integrable_withDensity_iff
      hU_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_fish1
    refine h_fish1.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ, ρ]
    rw [ENNReal.toReal_ofReal (hU_sc.logConcaveDensity_pos hκ x).le, mul_comm]
  have h_int_rhs2 : Integrable
      (fun x : E ↦ ‖∇ (fun y : E ↦ Real.log (ρ_π y / ρ y)) x‖ ^ 2 * ρ_π x) volume := by
    rw [logConcaveMeasure_def V_π, integrable_withDensity_iff
      hV_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at h_fish2
    refine h_fish2.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only [ρ, ρ_π]
    rw [ENNReal.toReal_ofReal (hV_sc.logConcaveDensity_pos hα_π x).le, mul_comm]
  have h_int2 : Integrable (fun x : E ↦ inner ℝ (∇ ψ x) (F x)) volume :=
    (h_int_rhs1.add h_int_rhs2).congr (ae_of_all _ fun x ↦ (h_inner_eq x).symm)
  have h_ibp_res :
      ∫ x : E, ψ x * wassersteinFlowOp V_π ρ x ∂volume =
        -relativeFisherInfo μ ρ ρ_π - relativeFisherInfo μ_π ρ_π ρ := by
    change ∫ x : E, ψ x * divVectorField F x ∂volume = _
    rw [integral_mul_divVectorField_eq_neg_integral_inner hψ_c1 hF_c1 h_ibp1 h_int2 h_ibp2]
    have h_sum_int : ∫ x : E, inner ℝ (∇ ψ x) (F x) ∂volume =
        relativeFisherInfo μ ρ ρ_π + relativeFisherInfo μ_π ρ_π ρ := by
      simp_rw [h_inner_eq]
      dsimp only [μ, μ_π]
      rw [integral_add h_int_rhs1 h_int_rhs2, relativeFisherInfo_def, relativeFisherInfo_def,
        logConcaveMeasure_def U, logConcaveMeasure_def V_π,
        integral_withDensity_eq_integral_toReal_smul
          hU_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul
          hV_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
          (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      congr 1
      · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [φ, ρ, ρ_π]
        rw [ENNReal.toReal_ofReal (hU_sc.logConcaveDensity_pos hκ x).le, smul_eq_mul, mul_comm]
      · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only [ρ, ρ_π]
        rw [ENNReal.toReal_ofReal (hV_sc.logConcaveDensity_pos hα_π x).le, smul_eq_mul, mul_comm]
    rw [h_sum_int]; ring
  have hlsi1 := klDiv_le_div_relativeFisherInfo_of_strongConvexOn hκ hU_sc hα_π hV_sc h_fish1
  have hlsi2 := klDiv_le_div_relativeFisherInfo_of_strongConvexOn hα_π hV_sc hκ hU_sc h_fish2
  have hfish1_ge : 2 * min α_π κ * (InformationTheory.klDiv μ μ_π).toReal ≤
      relativeFisherInfo μ ρ ρ_π := by
    have h1 : 2 * α_π * (InformationTheory.klDiv μ μ_π).toReal ≤ relativeFisherInfo μ ρ ρ_π := by
      have hmul := mul_le_mul_of_nonneg_left hlsi1 (by positivity : 0 ≤ 2 * α_π)
      have heq : 2 * α_π * ((1 / (2 * α_π)) * relativeFisherInfo μ ρ ρ_π) =
          relativeFisherInfo μ ρ ρ_π := by field_simp [hα_π.ne']
      linarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_left α_π κ) zero_le_two) ENNReal.toReal_nonneg).trans h1
  have hfish2_ge : 2 * min α_π κ * (InformationTheory.klDiv μ_π μ).toReal ≤
      relativeFisherInfo μ_π ρ_π ρ := by
    have h2 : 2 * κ * (InformationTheory.klDiv μ_π μ).toReal ≤ relativeFisherInfo μ_π ρ_π ρ := by
      have hmul := mul_le_mul_of_nonneg_left hlsi2 (by positivity : 0 ≤ 2 * κ)
      have heq : 2 * κ * ((1 / (2 * κ)) * relativeFisherInfo μ_π ρ_π ρ) =
          relativeFisherInfo μ_π ρ_π ρ := by field_simp [hκ.ne']
      linarith
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (min_le_right α_π κ) zero_le_two) ENNReal.toReal_nonneg).trans h2
  have hJ_eq : (InformationTheory.jeffreysDiv μ μ_π).toReal =
      (InformationTheory.klDiv μ μ_π).toReal + (InformationTheory.klDiv μ_π μ).toReal := by
    rw [InformationTheory.jeffreysDiv_def,
      ENNReal.toReal_add (hU.klDiv_ne_top hV_π) (hV_π.klDiv_ne_top hU)]
  have h_min_bound :
      -relativeFisherInfo μ ρ ρ_π - relativeFisherInfo μ_π ρ_π ρ ≤
        -2 * min α_π κ * (InformationTheory.jeffreysDiv μ μ_π).toReal := by
    rw [hJ_eq]
    linarith
  refine ⟨h_ibp_res, h_min_bound, fun hhalf ↦ ?_, fun hhalf hJ_pos ↦ ?_⟩
  · have hα_le : α_π ≤ 2 * min α_π κ := by
      rcases le_total α_π κ with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hmul := mul_le_mul_of_nonneg_right hα_le
      (ENNReal.toReal_nonneg (a := InformationTheory.jeffreysDiv μ μ_π))
    linarith
  · have hα_lt : α_π < 2 * min α_π κ := by
      rcases le_total α_π κ with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    have hmul := mul_lt_mul_of_pos_right hα_lt hJ_pos
    linarith

/-- **Fisher--Rao dissipation on Jeffreys' divergence** (Eqs. `(15)`–`(17)`, lines 540–552):
for strongly log-concave smooth $\mu \propto e^{-U}$ and $\pi \propto e^{-V_\pi}$,
1. $-\int \frac{\rho_\pi}{\rho} f_{\mathrm{FR}}(\rho)\,dx = -J(\mu, \pi)$,
2. $\int \log\frac{\rho}{\rho_\pi} f_{\mathrm{FR}}(\rho)\,dx =
   -\mathrm{Var}_\mu[\log(\rho / \rho_\pi)] \le 0$,
3. $\int (\log(\rho / \rho_\pi) - \rho_\pi / \rho) f_{\mathrm{FR}}(\rho)\,dx \le -J(\mu, \pi)$
   (and strictly $< -J(\mu, \pi)$ when $\mathrm{Var}_\mu[\log(\rho / \rho_\pi)] > 0$). -/
theorem fisherRao_jeffreys_dissipation {U V_π : E → ℝ} {κ L_U α_π L_π : ℝ}
    (hU : StrongLogConcaveSmoothPotential U κ L_U)
    (hV_π : StrongLogConcaveSmoothPotential V_π α_π L_π) :
    (-(∫ x : E,
      (logConcaveDensity V_π x / logConcaveDensity U x) *
        fisherRaoFlowOp V_π (logConcaveDensity U) x ∂volume) =
      -(InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal) ∧
    ((∫ x : E,
      Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
        fisherRaoFlowOp V_π (logConcaveDensity U) x ∂volume =
      -variance (fun x : E ↦ Real.log (logConcaveDensity U x / logConcaveDensity V_π x))
        (logConcaveMeasure U)) ∧
      ∫ x : E,
        Real.log (logConcaveDensity U x / logConcaveDensity V_π x) *
          fisherRaoFlowOp V_π (logConcaveDensity U) x ∂volume ≤ 0) ∧
    (∫ x : E,
      (Real.log (logConcaveDensity U x / logConcaveDensity V_π x) -
        logConcaveDensity V_π x / logConcaveDensity U x) *
        fisherRaoFlowOp V_π (logConcaveDensity U) x ∂volume ≤
      -(InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal) ∧
    (0 < variance (fun x : E ↦ Real.log (logConcaveDensity U x / logConcaveDensity V_π x))
        (logConcaveMeasure U) →
      ∫ x : E,
        (Real.log (logConcaveDensity U x / logConcaveDensity V_π x) -
          logConcaveDensity V_π x / logConcaveDensity U x) *
          fisherRaoFlowOp V_π (logConcaveDensity U) x ∂volume <
        -(InformationTheory.jeffreysDiv (logConcaveMeasure U) (logConcaveMeasure V_π)).toReal) := by
  have hκ : 0 < κ := hU.1
  have hU_sc : StrongConvexOn Set.univ κ U := hU.2.2.2.1
  have hα_π : 0 < α_π := hV_π.1
  have hV_sc : StrongConvexOn Set.univ α_π V_π := hV_π.2.2.2.1
  have h_int1 := integrable_log_density_div_mul_logConcaveDensity hU hV_π
  have h_int2 := integrable_log_density_div_mul_logConcaveDensity hV_π hU
  have h_int_sq := hU.integrable_log_density_div_sq_mul_density hV_π
  let μ : Measure E := logConcaveMeasure U
  let μ_π : Measure E := logConcaveMeasure V_π
  let ρ : E → ℝ := logConcaveDensity U
  let ρ_π : E → ℝ := logConcaveDensity V_π
  let φ : E → ℝ := fun x ↦ Real.log (ρ x / ρ_π x)
  let c : ℝ := ∫ y : E, φ y * ρ y ∂volume
  have _ : IsProbabilityMeasure μ := hU_sc.isProbabilityMeasure_logConcaveMeasure hκ
  have _ : IsProbabilityMeasure μ_π := hV_sc.isProbabilityMeasure_logConcaveMeasure hα_π
  have hc_kl : c = (InformationTheory.klDiv μ μ_π).toReal :=
    (toReal_klDiv_logConcaveMeasure hκ hU_sc hα_π hV_sc).symm
  have hJ_eq : (InformationTheory.jeffreysDiv μ μ_π).toReal =
      (InformationTheory.klDiv μ μ_π).toReal + (InformationTheory.klDiv μ_π μ).toReal := by
    rw [InformationTheory.jeffreysDiv_def,
      ENNReal.toReal_add (hU.klDiv_ne_top hV_π) (hV_π.klDiv_ne_top hU)]
  have h_eq15 : -(∫ x : E, (ρ_π x / ρ x) * fisherRaoFlowOp V_π ρ x ∂volume) =
      -(InformationTheory.jeffreysDiv μ μ_π).toReal := by
    have hpt (x : E) : (ρ_π x / ρ x) * fisherRaoFlowOp V_π ρ x =
        Real.log (ρ_π x / ρ x) * ρ_π x + c * ρ_π x := by
      have hρ_pos : 0 < ρ x := hU_sc.logConcaveDensity_pos hκ x
      rw [fisherRaoFlowOp_def]
      have hlog_inv : Real.log (ρ_π x / ρ x) = -Real.log (ρ x / ρ_π x) := by
        rw [show ρ_π x / ρ x = (ρ x / ρ_π x)⁻¹ from (inv_div _ _).symm, Real.log_inv]
      dsimp only [c, φ]
      rw [hlog_inv]
      field_simp [hρ_pos.ne']
      ring
    simp_rw [hpt]
    rw [integral_add h_int2 ((hV_sc.integrable_logConcaveDensity hα_π).const_mul c),
      integral_const_mul, hV_sc.integral_logConcaveDensity hα_π, mul_one,
      ← toReal_klDiv_logConcaveMeasure hα_π hV_sc hκ hU_sc, hc_kl, hJ_eq]
    ring
  have hφ_memLp2 : MemLp φ 2 μ := by
    have hφ_meas :
        AEStronglyMeasurable
          (fun x : E ↦ Real.log (logConcaveDensity U x / logConcaveDensity V_π x))
          (logConcaveMeasure U) :=
      ((hU_sc.continuous_logConcaveDensity.div
        hV_sc.continuous_logConcaveDensity fun x ↦ (hV_sc.logConcaveDensity_pos hα_π x).ne').log
        fun x ↦ (div_pos (hU_sc.logConcaveDensity_pos hκ x)
          (hV_sc.logConcaveDensity_pos hα_π x)).ne').aestronglyMeasurable
    dsimp only [φ, ρ, ρ_π, μ]
    rw [memLp_two_iff_integrable_sq hφ_meas]
    rw [logConcaveMeasure_def U, integrable_withDensity_iff
      hU_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine h_int_sq.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hU_sc.logConcaveDensity_pos hκ x).le, mul_comm]
  have hvar_eq : variance φ μ = ∫ x : E, (φ x - c) ^ 2 * ρ x ∂volume := by
    have hc_mu : ∫ y : E, φ y ∂μ = c := by
      dsimp only [μ]
      rw [logConcaveMeasure_def U, integral_withDensity_eq_integral_toReal_smul
        hU_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [c, φ, ρ]
      rw [ENNReal.toReal_ofReal (hU_sc.logConcaveDensity_pos hκ x).le, smul_eq_mul, mul_comm]
    rw [variance_eq_integral hφ_memLp2.aemeasurable, hc_mu]
    dsimp only [μ]
    rw [logConcaveMeasure_def U,
      integral_withDensity_eq_integral_toReal_smul
        hU_sc.continuous_logConcaveDensity.measurable.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [φ, ρ]
    rw [ENNReal.toReal_ofReal (hU_sc.logConcaveDensity_pos hκ x).le, smul_eq_mul, mul_comm]
  have h_eq16 : ∫ x : E, φ x * fisherRaoFlowOp V_π ρ x ∂volume = -variance φ μ := by
    have hpt (x : E) : φ x * fisherRaoFlowOp V_π ρ x =
        -((φ x - c) ^ 2 * ρ x + c * (φ x * ρ x - c * ρ x)) := by
      rw [fisherRaoFlowOp_def]
      dsimp only [c, φ, ρ, ρ_π]
      ring
    simp_rw [hpt]
    have h_sq_sub : Integrable (fun x : E ↦ (φ x - c) ^ 2 * ρ x) volume := by
      have heq : (fun x : E ↦ (φ x - c) ^ 2 * ρ x) =
          fun x : E ↦ φ x ^ 2 * ρ x - (2 * c) * (φ x * ρ x) + c ^ 2 * ρ x := by
        ext x; ring
      rw [heq]
      exact (h_int_sq.sub (h_int1.const_mul _)).add
        ((hU_sc.integrable_logConcaveDensity hκ).const_mul _)
    have h_lin_sub : Integrable (fun x : E ↦ c * (φ x * ρ x - c * ρ x)) volume :=
      (h_int1.sub ((hU_sc.integrable_logConcaveDensity hκ).const_mul c)).const_mul c
    rw [integral_neg, integral_add h_sq_sub h_lin_sub, integral_const_mul,
      integral_sub h_int1 ((hU_sc.integrable_logConcaveDensity hκ).const_mul c),
      integral_const_mul, hU_sc.integral_logConcaveDensity hκ, mul_one, ← hvar_eq]
    dsimp only [c]
    ring
  have h_int_a : Integrable (fun x : E ↦ φ x * fisherRaoFlowOp V_π ρ x) volume := by
    have hpt (x : E) : φ x * fisherRaoFlowOp V_π ρ x = -(φ x ^ 2 * ρ x) + c * (φ x * ρ x) := by
      rw [fisherRaoFlowOp_def]; dsimp only [c, φ, ρ, ρ_π]; ring
    simp_rw [hpt]
    exact h_int_sq.neg.add (h_int1.const_mul c)
  have h_int_b : Integrable (fun x : E ↦ (ρ_π x / ρ x) * fisherRaoFlowOp V_π ρ x) volume := by
    have hpt (x : E) : (ρ_π x / ρ x) * fisherRaoFlowOp V_π ρ x =
        Real.log (ρ_π x / ρ x) * ρ_π x + c * ρ_π x := by
      have hρ_pos : 0 < ρ x := hU_sc.logConcaveDensity_pos hκ x
      rw [fisherRaoFlowOp_def]
      have hlog_inv : Real.log (ρ_π x / ρ x) = -Real.log (ρ x / ρ_π x) := by
        rw [show ρ_π x / ρ x = (ρ x / ρ_π x)⁻¹ from (inv_div _ _).symm, Real.log_inv]
      dsimp only [c, φ]; rw [hlog_inv]; field_simp [hρ_pos.ne']; ring
    simp_rw [hpt]
    exact h_int2.add ((hV_sc.integrable_logConcaveDensity hα_π).const_mul c)
  have h_comb : ∫ x : E, (φ x - ρ_π x / ρ x) * fisherRaoFlowOp V_π ρ x ∂volume =
      -variance φ μ - (InformationTheory.jeffreysDiv μ μ_π).toReal := by
    simp_rw [sub_mul]
    rw [integral_sub h_int_a h_int_b, h_eq16]
    linarith [h_eq15]
  refine ⟨h_eq15, ⟨h_eq16, by linarith [variance_nonneg φ μ]⟩, ?_, fun hvar_pos ↦ ?_⟩
  · linarith [variance_nonneg φ μ]
  · linarith

end DissipationIdentities

end Papers.arxiv_2609_18118

end

end
