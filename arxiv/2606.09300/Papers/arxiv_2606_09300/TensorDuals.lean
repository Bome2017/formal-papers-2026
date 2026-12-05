module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo De Leonardis, Alessandro
   Mazzoccoli, Pierluigi Vellucci, "Chirp-Induced Non-Separable Gabor Windows on
   $\mathbb{R}^d$", arXiv:2606.09300, https://arxiv.org/abs/2606.09300. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09300.Defs
public import PaperLib.Analysis.Gabor.DualWindow
public import PaperLib.Analysis.Gabor.Ambiguity
public import PaperLib.Analysis.SeipSamplingInterpolation.TensorFrame
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FubiniTensor.Basic

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Product

/-!
# Tensor-Product Dual Gabor Pairs on Separable Lattices

Formalization of Section 3 (`prop:tensor_duals`) of De Leonardis, Mazzoccoli, and Vellucci,
"Chirp-Induced Non-Separable Gabor Windows on $\mathbb{R}^d$" (`arXiv:2606.09300`):
tensor products of dual Hilbert frames, the coordinate-splitting Fubini isometry for
`L²(ℝᵈ, ℂ)`, `d`-fold tensor windows, and dual Gabor frame pairs on separable lattices
`productLattice a b` together with smoothness and compact support inheritance.
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2606_09300

/-! ### General Hilbert tensor dual frames -/

section HilbertTensorDuals

/-- The Hilbert tensor product of two dual frame pairs is a dual frame pair on the completed
Hilbert tensor product. -/
theorem isDualFrame_tmul {𝕜 H₁ H₂ ι₁ ι₂ : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]
    {v₁ w₁ : ι₁ → H₁} {v₂ w₂ : ι₂ → H₂}
    (h₁ : InnerProductSpace.IsDualFrame 𝕜 v₁ w₁)
    (h₂ : InnerProductSpace.IsDualFrame 𝕜 v₂ w₂) :
    InnerProductSpace.IsDualFrame 𝕜
      (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (v₁ p.1) (v₂ p.2))
      (fun p : ι₁ × ι₂ ↦ HilbertTensor.tmul 𝕜 (w₁ p.1) (w₂ p.2)) := by
  obtain ⟨⟨Bv₁, hv₁⟩, ⟨Bw₁, hw₁⟩, _, _⟩ := InnerProductSpace.isDualFrame_iff.mp h₁
  obtain ⟨⟨Bv₂, hv₂⟩, ⟨Bw₂, hw₂⟩, _, _⟩ := InnerProductSpace.isDualFrame_iff.mp h₂
  have hid₁ : hw₁.synthesisCLM.comp hv₁.analysisCLM = ContinuousLinearMap.id 𝕜 H₁ :=
    (InnerProductSpace.isDualFrame_iff_synthesisCLM_comp_analysisCLM hv₁ hw₁).mp h₁
  have hid₂ : hw₂.synthesisCLM.comp hv₂.analysisCLM = ContinuousLinearMap.id 𝕜 H₂ :=
    (InnerProductSpace.isDualFrame_iff_synthesisCLM_comp_analysisCLM hv₂ hw₂).mp h₂
  refine (InnerProductSpace.isDualFrame_iff_synthesisCLM_comp_analysisCLM
    (hv₁.tmul hv₂) (hw₁.tmul hw₂)).mpr ?_
  rw [hw₁.synthesisCLM_tmul hw₂, hv₁.analysisCLM_tmul hv₂, comp_assoc]
  have hcancel :
      ((HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂)).symm :
        lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2 →L[𝕜]
          HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2)).comp
      ((HilbertTensor.lpTwoEquiv (𝕜 := 𝕜) (ι₁ := ι₁) (ι₂ := ι₂) :
        HilbertTensor 𝕜 (lp (fun _ : ι₁ ↦ 𝕜) 2) (lp (fun _ : ι₂ ↦ 𝕜) 2) →L[𝕜]
          lp (fun _ : ι₁ × ι₂ ↦ 𝕜) 2) ∘L
        HilbertTensor.mapL hv₁.analysisCLM hv₂.analysisCLM) =
      HilbertTensor.mapL hv₁.analysisCLM hv₂.analysisCLM := by
    ext z
    simp
  rw [hcancel, ← HilbertTensor.mapL_comp, hid₁, hid₂, HilbertTensor.mapL_id_id]

end HilbertTensorDuals

/-! ### Coordinate-splitting Fubini isometry and `d`-fold tensor products in `L²(ℝᵈ)` -/

section TensorProductLp

/-- Split a vector in `ℝ^{n+1}` into its first coordinate and tail vector in `ℝⁿ`. -/
def splitHead (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ℝ × EuclideanSpace ℝ (Fin n) :=
  (x 0, WithLp.toLp 2 (fun j : Fin n ↦ x j.succ))

theorem splitHead_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    splitHead n x = (x 0, WithLp.toLp 2 (fun j : Fin n ↦ x j.succ)) := by
  rfl

theorem splitHead_fst (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (splitHead n x).1 = x 0 := by
  rfl

theorem splitHead_snd (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (splitHead n x).2 = WithLp.toLp 2 (fun j : Fin n ↦ x j.succ) := by
  rfl

/-- Prepend a scalar coordinate to a vector in `ℝⁿ` to form a vector in `ℝ^{n+1}`. -/
def consHead (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2))

theorem consHead_def (n : ℕ) (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    consHead n p = WithLp.toLp 2 (Fin.cons p.1 (WithLp.ofLp p.2)) := by
  rfl

theorem splitHead_comp_consHead (n : ℕ) :
    splitHead n ∘ consHead n = id := by
  ext ⟨t, y⟩ <;> simp [splitHead_def, consHead_def]

theorem consHead_comp_splitHead (n : ℕ) :
    consHead n ∘ splitHead n = id := by
  ext x i
  refine Fin.cases ?_ ?_ i <;> simp [splitHead_def, consHead_def]

private lemma splitHead_eq_comp (n : ℕ) :
    splitHead n =
      Prod.map id (WithLp.toLp 2) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0 ∘
        WithLp.ofLp := by
  ext x <;> rfl

private lemma consHead_eq_comp (n : ℕ) :
    consHead n =
      WithLp.toLp 2 ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm ∘
        Prod.map id WithLp.ofLp := by
  ext ⟨t, y⟩ i
  refine Fin.cases ?_ ?_ i <;> simp [consHead_def]

theorem measurePreserving_splitHead (n : ℕ) :
    MeasurePreserving (splitHead n)
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1))))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) := by
  rw [splitHead_eq_comp n]
  have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)
      volume volume :=
    PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0)
      (volume : Measure (Fin (n + 1) → ℝ))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ volume) 0
  have h3 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (WithLp.toLp 2 : (Fin n → ℝ) → _))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_toLp (Fin n))
  exact h3.comp (h2.comp h1)

theorem measurePreserving_consHead (n : ℕ) :
    MeasurePreserving (consHead n)
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
      (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [consHead_eq_comp n]
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → _))
      (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n)))
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
    (MeasurePreserving.id (volume : Measure ℝ)).prod (PiLp.volume_preserving_ofLp (Fin n))
  have h2 : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
      ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ)))
      (volume : Measure (Fin (n + 1) → ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ volume) 0).symm
  have h3 : MeasurePreserving (WithLp.toLp 2 : (Fin (n + 1) → ℝ) → _)
      (volume : Measure (Fin (n + 1) → ℝ)) volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  exact h3.comp (h2.comp h1)

private lemma quasiMeasurePreserving_coord {d : ℕ} (j : Fin d) :
    QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin d) ↦ x j)
      (volume : Measure (EuclideanSpace ℝ (Fin d))) (volume : Measure ℝ) := by
  cases d with
  | zero => exact j.elim0
  | succ n =>
    have hcomp : (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) =
        Prod.fst ∘ MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j ∘
          WithLp.ofLp := by
      ext x
      rfl
    rw [hcomp]
    have h1 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ (Fin (n + 1)) → Fin (n + 1) → ℝ)
        volume volume :=
      PiLp.volume_preserving_ofLp (Fin (n + 1))
    have h2 : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
        (volume : Measure (Fin (n + 1) → ℝ))
        ((volume : Measure ℝ).prod (volume : Measure (Fin n → ℝ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ volume) j
    exact (Measure.quasiMeasurePreserving_fst).comp (h2.comp h1).quasiMeasurePreserving

/-- Coordinate-splitting Fubini linear isometry equivalence identifying
`HilbertTensor ℂ L²(ℝ) L²(ℝⁿ)` with `L²(ℝ^{n+1})`. -/
def fubiniSplitEquiv (n : ℕ) :
    HilbertTensor ℂ (Lp ℂ 2 (volume : Measure ℝ))
      (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))) :=
  (HilbertTensor.fubiniIsometry ℂ (volume : Measure ℝ)
    (volume : Measure (EuclideanSpace ℝ (Fin n)))).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ
      (measurePreserving_splitHead n)
      (measurePreserving_consHead n)
      (ae_of_all _ fun p ↦ congrFun (splitHead_comp_consHead n) p))

theorem fubiniSplitEquiv_def (n : ℕ) :
    fubiniSplitEquiv n =
      (HilbertTensor.fubiniIsometry ℂ (volume : Measure ℝ)
        (volume : Measure (EuclideanSpace ℝ (Fin n)))).trans
        (Lp.compMeasurePreservingₗᵢEquiv ℂ
          (measurePreserving_splitHead n)
          (measurePreserving_consHead n)
          (ae_of_all _ fun p ↦ congrFun (splitHead_comp_consHead n) p)) := by
  rfl

theorem coeFn_fubiniSplitEquiv_tmul (n : ℕ) (f₀ : Lp ℂ 2 (volume : Measure ℝ))
    (F : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    (⇑(fubiniSplitEquiv n (HilbertTensor.tmul ℂ f₀ F)) :
        EuclideanSpace ℝ (Fin (n + 1)) → ℂ) =ᵐ[volume]
      fun x ↦ (f₀ : ℝ → ℂ) (x 0) * (F : EuclideanSpace ℝ (Fin n) → ℂ) ((splitHead n x).2) := by
  rw [fubiniSplitEquiv_def, LinearIsometryEquiv.trans_apply]
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ)
    (measurePreserving_splitHead n) (measurePreserving_consHead n)
    (ae_of_all _ fun p ↦ congrFun (splitHead_comp_consHead n) p)
    (HilbertTensor.fubiniIsometry ℂ (volume : Measure ℝ)
      (volume : Measure (EuclideanSpace ℝ (Fin n))) (HilbertTensor.tmul ℂ f₀ F))
  have h2 := (measurePreserving_splitHead n).quasiMeasurePreserving.ae_eq_comp
    (HilbertTensor.coeFn_fubiniIsometry_tmul (𝕜 := ℂ)
      (μ := (volume : Measure ℝ)) (ν := (volume : Measure (EuclideanSpace ℝ (Fin n)))) f₀ F)
  exact h1.trans h2

/-- Pointwise `d`-fold tensor product `(x₁, ..., x_d) ↦ ∏ j, g j (x j)` on `ℝᵈ`. -/
def tensorProductFun {d : ℕ} (g : Fin d → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∏ j : Fin d, g j (x j)

theorem tensorProductFun_def {d : ℕ} (g : Fin d → ℝ → ℂ) :
    tensorProductFun g = fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ j : Fin d, g j (x j) := by
  rfl

@[simp] theorem tensorProductFun_apply {d : ℕ} (g : Fin d → ℝ → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    tensorProductFun g x = ∏ j : Fin d, g j (x j) := by
  rfl

theorem memLp_const_one_finZero :
    MemLp (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℂ)) 2
      (volume : Measure (EuclideanSpace ℝ (Fin 0))) := by
  have hfin : IsFiniteMeasure (volume : Measure (EuclideanSpace ℝ (Fin 0))) := by
    rw [isFiniteMeasure_iff, volume_euclideanSpace_eq_dirac]
    simp
  exact memLp_const (1 : ℂ)

/-- A `d`-fold tensor product of `L²(ℝ)` functions belongs to `L²(ℝᵈ)`. -/
theorem memLp_tensorProductFun :
    ∀ {d : ℕ} {g : Fin d → ℝ → ℂ},
      (∀ j : Fin d, MemLp (g j) 2 (volume : Measure ℝ)) →
      MemLp (tensorProductFun g) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  | 0, g, _ => by
    have hconst : tensorProductFun g = fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℂ) := by
      ext x
      simp [tensorProductFun_apply]
    rw [hconst]
    exact memLp_const_one_finZero
  | n + 1, g, hg => by
    have ih : MemLp (tensorProductFun (fun j : Fin n ↦ g j.succ)) 2
        (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
      memLp_tensorProductFun (fun j ↦ hg j.succ)
    have hprod : MemLp
        (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          g 0 p.1 * tensorProductFun (fun j : Fin n ↦ g j.succ) p.2) 2
        (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))) :=
      (hg 0).mul_prod ih
    have hcomp :
        tensorProductFun g =
          (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
            g 0 p.1 * tensorProductFun (fun j : Fin n ↦ g j.succ) p.2) ∘ splitHead n := by
      ext x
      simp [tensorProductFun_apply, Fin.prod_univ_succ, splitHead_def]
    rw [hcomp]
    exact hprod.comp_measurePreserving (measurePreserving_splitHead n)

/-- Inductively constructed `d`-fold Hilbert tensor product in `L²(ℝᵈ, ℂ)`. -/
def tensorProductLp :
    {d : ℕ} → (Fin d → Lp ℂ 2 (volume : Measure ℝ)) →
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
  | 0, _ => memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ))
  | n + 1, g =>
      fubiniSplitEquiv n (HilbertTensor.tmul ℂ (g 0) (tensorProductLp (fun j ↦ g j.succ)))

theorem tensorProductLp_zero (g : Fin 0 → Lp ℂ 2 (volume : Measure ℝ)) :
    tensorProductLp g = memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ)) := by
  rfl

theorem tensorProductLp_succ {n : ℕ} (g : Fin (n + 1) → Lp ℂ 2 (volume : Measure ℝ)) :
    tensorProductLp g =
      fubiniSplitEquiv n (HilbertTensor.tmul ℂ (g 0) (tensorProductLp (fun j ↦ g j.succ))) := by
  rfl

theorem coeFn_tensorProductLp :
    ∀ {d : ℕ} (g : Fin d → Lp ℂ 2 (volume : Measure ℝ)),
      (⇑(tensorProductLp g) : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ ∏ j : Fin d, (g j : ℝ → ℂ) (x j)
  | 0, g => by
    rw [tensorProductLp_zero]
    filter_upwards [memLp_const_one_finZero.coeFn_toLp] with x hx
    rw [Fin.prod_univ_zero]
    exact hx
  | n + 1, g => by
    rw [tensorProductLp_succ]
    have h1 := coeFn_fubiniSplitEquiv_tmul n (g 0) (tensorProductLp (fun j ↦ g j.succ))
    have h2 :
        (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (tensorProductLp (fun j ↦ g j.succ) : EuclideanSpace ℝ (Fin n) → ℂ)
            ((splitHead n x).2)) =ᵐ[volume]
          fun x ↦ ∏ j : Fin n, (g j.succ : ℝ → ℂ) (x j.succ) := by
      have hq : QuasiMeasurePreserving (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
          (splitHead n x).2) volume volume :=
        Measure.quasiMeasurePreserving_snd.comp
          (measurePreserving_splitHead n).quasiMeasurePreserving
      filter_upwards [hq.ae_eq_comp (coeFn_tensorProductLp (fun j ↦ g j.succ))] with x hx
      simpa [splitHead_snd] using hx
    filter_upwards [h1, h2] with x hx1 hx2
    rw [hx1, hx2, Fin.prod_univ_succ]

theorem tensorProductLp_toLp {d : ℕ} {g : Fin d → ℝ → ℂ}
    (hg : ∀ j : Fin d, MemLp (g j) 2 (volume : Measure ℝ)) :
    tensorProductLp (fun j ↦ (hg j).toLp (g j)) =
      (memLp_tensorProductFun hg).toLp (tensorProductFun g) := by
  refine Lp.ext ?_
  have hcoord : ∀ j : Fin d,
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ((hg j).toLp (g j) : ℝ → ℂ) (x j)) =ᵐ[volume]
        fun x ↦ g j (x j) := fun j ↦
    (quasiMeasurePreserving_coord j).ae_eq_comp (hg j).coeFn_toLp
  have hall : (∀ᵐ x : EuclideanSpace ℝ (Fin d),
      ∀ j : Fin d, ((hg j).toLp (g j) : ℝ → ℂ) (x j) = g j (x j)) :=
    ae_all_iff.mpr hcoord
  filter_upwards [coeFn_tensorProductLp (fun j ↦ (hg j).toLp (g j)),
    (memLp_tensorProductFun hg).coeFn_toLp, hall] with x hL hR hx
  rw [hL, hR, tensorProductFun_apply]
  exact Finset.prod_congr rfl fun j _ ↦ hx j

private lemma inner_finZero_one_one :
    ⟪memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ)),
      memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ))⟫_ℂ = 1 := by
  rw [L2.inner_def]
  have hae :
      (fun x : EuclideanSpace ℝ (Fin 0) ↦
        inner ℂ ((memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ)) :
          EuclideanSpace ℝ (Fin 0) → ℂ) x)
          ((memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ)) :
            EuclideanSpace ℝ (Fin 0) → ℂ) x)) =ᵐ[volume]
        fun _ ↦ (1 : ℂ) := by
    filter_upwards [memLp_const_one_finZero.coeFn_toLp] with x hx
    rw [hx]
    simp
  rw [integral_congr_ae hae, volume_euclideanSpace_eq_dirac, integral_dirac]

theorem inner_tensorProductLp :
    ∀ {d : ℕ} (f h : Fin d → Lp ℂ 2 (volume : Measure ℝ)),
      ⟪tensorProductLp f, tensorProductLp h⟫_ℂ = ∏ j : Fin d, ⟪f j, h j⟫_ℂ
  | 0, f, h => by
    rw [tensorProductLp_zero, tensorProductLp_zero, inner_finZero_one_one, Fin.prod_univ_zero]
  | n + 1, f, h => by
    rw [tensorProductLp_succ, tensorProductLp_succ, LinearIsometryEquiv.inner_map_map,
      HilbertTensor.inner_tmul, inner_tensorProductLp, Fin.prod_univ_succ]

theorem norm_tensorProductLp_sq :
    ∀ {d : ℕ} (f : Fin d → Lp ℂ 2 (volume : Measure ℝ)),
      ‖tensorProductLp f‖ ^ 2 = ∏ j : Fin d, ‖f j‖ ^ 2
  | 0, f => by
    have hc : (‖tensorProductLp f‖ : ℂ) ^ 2 = (1 : ℂ) := by
      have h1 := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (tensorProductLp f)).symm
      rw [inner_tensorProductLp, Fin.prod_univ_zero] at h1
      simpa using h1
    have h1 : ‖tensorProductLp f‖ ^ 2 = 1 := by exact_mod_cast hc
    rw [h1, Fin.prod_univ_zero]
  | n + 1, f => by
    rw [tensorProductLp_succ, LinearIsometryEquiv.norm_map, HilbertTensor.norm_tmul, mul_pow,
      norm_tensorProductLp_sq, Fin.prod_univ_succ]

theorem timeFreqShiftLp_tensorProductLp {d : ℕ}
    (x ω : EuclideanSpace ℝ (Fin d)) (g : Fin d → Lp ℂ 2 (volume : Measure ℝ)) :
    Gabor.Euclidean.timeFreqShiftLp x ω (tensorProductLp g) =
      tensorProductLp (fun j ↦ Gabor.timeFreqShiftLp (x j) (ω j) (g j)) := by
  refine Lp.ext ?_
  have hLHS :
      (⇑(Gabor.Euclidean.timeFreqShiftLp x ω (tensorProductLp g)) :
          EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (⟪t, ω⟫_ℝ : ℂ)) *
          ∏ j : Fin d, (g j : ℝ → ℂ) (t j - x j) := by
    have hsub :
        (fun t : EuclideanSpace ℝ (Fin d) ↦ (tensorProductLp g : _ → ℂ) (t - x)) =ᵐ[volume]
          fun t ↦ ∏ j : Fin d, (g j : ℝ → ℂ) (t j - x j) := by
      have hmp := (measurePreserving_sub_right
        (volume : Measure (EuclideanSpace ℝ (Fin d))) x).quasiMeasurePreserving
      filter_upwards [hmp.ae_eq_comp (coeFn_tensorProductLp g)] with t ht
      simpa using ht
    filter_upwards [Gabor.Euclidean.coeFn_timeFreqShiftLp x ω (tensorProductLp g), hsub]
      with t htf htprod
    rw [htf, Gabor.Euclidean.timeFreqShiftFun_apply, htprod]
  have hcoord : ∀ j : Fin d,
      (fun t : EuclideanSpace ℝ (Fin d) ↦
        (Gabor.timeFreqShiftLp (x j) (ω j) (g j) : ℝ → ℂ) (t j)) =ᵐ[volume]
        fun t ↦ Complex.exp (2 * Real.pi * Complex.I * (ω j : ℂ) * (t j : ℂ)) *
          (g j : ℝ → ℂ) (t j - x j) := fun j ↦ by
    filter_upwards [(quasiMeasurePreserving_coord j).ae_eq_comp
      (Gabor.coeFn_timeFreqShiftLp (x j) (ω j) (g j))] with t ht
    simpa [Gabor.timeFreqShiftFun_apply] using ht
  have hall : ∀ᵐ t : EuclideanSpace ℝ (Fin d),
      ∀ j : Fin d,
        (Gabor.timeFreqShiftLp (x j) (ω j) (g j) : ℝ → ℂ) (t j) =
          Complex.exp (2 * Real.pi * Complex.I * (ω j : ℂ) * (t j : ℂ)) *
            (g j : ℝ → ℂ) (t j - x j) :=
    ae_all_iff.mpr hcoord
  filter_upwards [hLHS, coeFn_tensorProductLp (fun j ↦ Gabor.timeFreqShiftLp (x j) (ω j) (g j)),
    hall] with t hL hR ht
  rw [hL, hR]
  trans ∏ j : Fin d,
      (Complex.exp (2 * Real.pi * Complex.I * (ω j : ℂ) * (t j : ℂ)) *
        (g j : ℝ → ℂ) (t j - x j))
  · rw [Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  · exact (Finset.prod_congr rfl fun j _ ↦ ht j).symm

end TensorProductLp

/-! ### Proposition (`prop:tensor_duals`): Tensor-product dual Gabor pairs -/

section TensorDualGabor

private lemma isDualFrame_finZero_one :
    InnerProductSpace.IsDualFrame ℂ
      (fun _ : (Fin 0 → ℤ) × (Fin 0 → ℤ) ↦
        memLp_const_one_finZero.toLp (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℂ)))
      (fun _ : (Fin 0 → ℤ) × (Fin 0 → ℤ) ↦
        memLp_const_one_finZero.toLp (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (1 : ℂ))) := by
  let c₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 0))) :=
    memLp_const_one_finZero.toLp (fun _ ↦ (1 : ℂ))
  have hinner_eq : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 0))),
      ⟪c₁, f⟫_ℂ • c₁ = f := fun f ↦ by
    refine Lp.ext ?_
    have hcoeff : ⟪c₁, f⟫_ℂ = (f : EuclideanSpace ℝ (Fin 0) → ℂ) 0 := by
      rw [L2.inner_def]
      have hae :
          (fun x : EuclideanSpace ℝ (Fin 0) ↦
            inner ℂ ((c₁ : EuclideanSpace ℝ (Fin 0) → ℂ) x)
              ((f : EuclideanSpace ℝ (Fin 0) → ℂ) x)) =ᵐ[volume]
            fun x ↦ (f : EuclideanSpace ℝ (Fin 0) → ℂ) x := by
        filter_upwards [memLp_const_one_finZero.coeFn_toLp] with x hx
        rw [show (c₁ : EuclideanSpace ℝ (Fin 0) → ℂ) x = 1 from hx]
        simp
      rw [integral_congr_ae hae]
      let g : EuclideanSpace ℝ (Fin 0) → ℂ := ⇑f
      change ∫ x, g x ∂(volume : Measure (EuclideanSpace ℝ (Fin 0))) = g 0
      rw [volume_euclideanSpace_eq_dirac, integral_dirac]
    have hsmul :
        (⇑(⟪c₁, f⟫_ℂ • c₁) : EuclideanSpace ℝ (Fin 0) → ℂ) =ᵐ[volume]
          fun _ ↦ ⟪c₁, f⟫_ℂ := by
      filter_upwards [Lp.coeFn_smul ⟪c₁, f⟫_ℂ c₁, memLp_const_one_finZero.coeFn_toLp]
        with x hx1 hx2
      rw [hx1, Pi.smul_apply, smul_eq_mul, show (c₁ : EuclideanSpace ℝ (Fin 0) → ℂ) x = 1 from hx2,
        mul_one]
    filter_upwards [hsmul] with x hx
    rw [hx, hcoeff, Subsingleton.elim x 0]
  have hnorm_eq : ∀ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 0))),
      ‖⟪c₁, f⟫_ℂ‖ ^ 2 = ‖f‖ ^ 2 := fun f ↦ by
    have h1 := hinner_eq f
    conv_rhs => rw [← h1]
    have hc1_sq : (‖c₁‖ : ℂ) ^ 2 = (1 : ℂ) := by
      have hsq := (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) c₁).symm.trans inner_finZero_one_one
      simpa using hsq
    have hc1 : ‖c₁‖ ^ 2 = 1 := by exact_mod_cast hc1_sq
    rw [norm_smul, mul_pow, hc1, mul_one]
  have huniv :
      (Finset.univ : Finset ((Fin 0 → ℤ) × (Fin 0 → ℤ))) =
        {(Fin.elim0, Fin.elim0)} := by
    ext ⟨k, l⟩
    simp [Subsingleton.elim k Fin.elim0, Subsingleton.elim l Fin.elim0]
  have hb : InnerProductSpace.IsBesselFamily ℂ
      (fun _ : (Fin 0 → ℤ) × (Fin 0 → ℤ) ↦ c₁) 1 := by
    rw [InnerProductSpace.isBesselFamily_iff]
    refine ⟨zero_le_one, fun f ↦ ⟨(hasSum_fintype _).summable, ?_⟩⟩
    rw [(hasSum_fintype (fun _ : (Fin 0 → ℤ) × (Fin 0 → ℤ) ↦ ‖⟪c₁, f⟫_ℂ‖ ^ 2)).tsum_eq,
      huniv, Finset.sum_singleton, hnorm_eq f, one_mul]
  refine InnerProductSpace.isDualFrame_iff.mpr ⟨⟨1, hb⟩, ⟨1, hb⟩, ?_, ?_⟩
  · intro f
    have hs := hasSum_fintype
      (fun _ : (Fin 0 → ℤ) × (Fin 0 → ℤ) ↦ ⟪c₁, f⟫_ℂ • c₁)
    rw [huniv, Finset.sum_singleton] at hs
    exact (congrArg (HasSum _) (hinner_eq f)).mp hs
  · intro f
    have hs := hasSum_fintype
      (fun _ : (Fin 0 → ℤ) × (Fin 0 → ℤ) ↦ ⟪c₁, f⟫_ℂ • c₁)
    rw [huniv, Finset.sum_singleton] at hs
    exact (congrArg (HasSum _) (hinner_eq f)).mp hs

private def piConsEquiv (n : ℕ) :
    (ℤ × ℤ) × ((Fin n → ℤ) × (Fin n → ℤ)) ≃ (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) where
  toFun p := (Fin.cons p.1.1 p.2.1, Fin.cons p.1.2 p.2.2)
  invFun kl := ((kl.1 0, kl.2 0), (fun j ↦ kl.1 j.succ, fun j ↦ kl.2 j.succ))
  left_inv p := by
    rcases p with ⟨⟨k₀, l₀⟩, ⟨k', l'⟩⟩
    ext <;> simp
  right_inv kl := by
    rcases kl with ⟨k, l⟩
    ext i <;> refine Fin.cases ?_ ?_ i <;> simp

private lemma isDualFrame_tensorProductLp_pi :
    ∀ {d : ℕ} (a b : Fin d → ℝ) (g γ : Fin d → Lp ℂ 2 (volume : Measure ℝ)),
      (∀ j, Gabor.IsDualGaborWindowLp (g j) (γ j) (a j) (b j)) →
      InnerProductSpace.IsDualFrame ℂ
        (fun kl : (Fin d → ℤ) × (Fin d → ℤ) ↦
          Gabor.Euclidean.timeFreqShiftLp
            (WithLp.toLp 2 (fun j ↦ a j * (kl.1 j : ℝ)) : EuclideanSpace ℝ (Fin d))
            (WithLp.toLp 2 (fun j ↦ b j * (kl.2 j : ℝ)) : EuclideanSpace ℝ (Fin d))
            (tensorProductLp g))
        (fun kl : (Fin d → ℤ) × (Fin d → ℤ) ↦
          Gabor.Euclidean.timeFreqShiftLp
            (WithLp.toLp 2 (fun j ↦ a j * (kl.1 j : ℝ)) : EuclideanSpace ℝ (Fin d))
            (WithLp.toLp 2 (fun j ↦ b j * (kl.2 j : ℝ)) : EuclideanSpace ℝ (Fin d))
            (tensorProductLp γ))
  | 0, a, b, g, γ, _ => by
    simpa only [tensorProductLp_zero, Gabor.Euclidean.timeFreqShiftLp_zero_zero,
      Subsingleton.elim (WithLp.toLp 2 _) (0 : EuclideanSpace ℝ (Fin 0))] using
      isDualFrame_finZero_one
  | n + 1, a, b, g, γ, hdual => by
    have h0 : InnerProductSpace.IsDualFrame ℂ
        (Gabor.gaborSystemLp (g 0) (a 0) (b 0))
        (Gabor.gaborSystemLp (γ 0) (a 0) (b 0)) :=
      Gabor.isDualGaborWindowLp_iff.mp (hdual 0)
    have ih := isDualFrame_tensorProductLp_pi
      (fun j : Fin n ↦ a j.succ) (fun j : Fin n ↦ b j.succ)
      (fun j : Fin n ↦ g j.succ) (fun j : Fin n ↦ γ j.succ)
      (fun j ↦ hdual j.succ)
    have htmul := isDualFrame_tmul h0 ih
    have hmap :=
      (InnerProductSpace.isDualFrame_map_linearIsometryEquiv_iff
        (fubiniSplitEquiv n)).mpr htmul
    refine (InnerProductSpace.isDualFrame_comp_equiv_iff (piConsEquiv n)).mp ?_
    have hrewrite :
        ∀ (w : Fin (n + 1) → Lp ℂ 2 (volume : Measure ℝ)),
          (fun kl : (Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ) ↦
            Gabor.Euclidean.timeFreqShiftLp
              (WithLp.toLp 2 (fun j ↦ a j * (kl.1 j : ℝ)) : EuclideanSpace ℝ (Fin (n + 1)))
              (WithLp.toLp 2 (fun j ↦ b j * (kl.2 j : ℝ)) : EuclideanSpace ℝ (Fin (n + 1)))
              (tensorProductLp w)) ∘ (piConsEquiv n) =
          fun p : (ℤ × ℤ) × ((Fin n → ℤ) × (Fin n → ℤ)) ↦
            fubiniSplitEquiv n (HilbertTensor.tmul ℂ
              (Gabor.gaborSystemLp (w 0) (a 0) (b 0) p.1)
              (Gabor.Euclidean.timeFreqShiftLp
                (WithLp.toLp 2 (fun j ↦ a j.succ * (p.2.1 j : ℝ)) : EuclideanSpace ℝ (Fin n))
                (WithLp.toLp 2 (fun j ↦ b j.succ * (p.2.2 j : ℝ)) : EuclideanSpace ℝ (Fin n))
                (tensorProductLp (fun j ↦ w j.succ)))) := by
      intro w
      ext ⟨⟨k₀, l₀⟩, ⟨k', l'⟩⟩
      simp only [Function.comp_apply, piConsEquiv, Equiv.coe_fn_mk]
      rw [timeFreqShiftLp_tensorProductLp, tensorProductLp_succ, timeFreqShiftLp_tensorProductLp]
      simp [Gabor.gaborSystemLp_apply]
    exact (congrArg₂ (InnerProductSpace.IsDualFrame ℂ) (hrewrite g) (hrewrite γ)).mpr hmap

private def productLatticeEquiv {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) :
    ((Fin d → ℤ) × (Fin d → ℤ)) ≃ ↥(productLattice a b) :=
  Equiv.ofBijective
    (fun kl ↦ ⟨(WithLp.toLp 2 (fun j ↦ a j * (kl.1 j : ℝ)),
      WithLp.toLp 2 (fun j ↦ b j * (kl.2 j : ℝ))),
      mem_productLattice_iff.mpr ⟨⟨kl.1, rfl⟩, ⟨kl.2, rfl⟩⟩⟩)
    ⟨by
      rintro ⟨k₁, l₁⟩ ⟨k₂, l₂⟩ h
      have hp := congrArg Subtype.val h
      have h1 : ∀ j, a j * (k₁ j : ℝ) = a j * (k₂ j : ℝ) := fun j ↦ by
        simpa using congrFun (congrArg WithLp.ofLp (congrArg Prod.fst hp)) j
      have h2 : ∀ j, b j * (l₁ j : ℝ) = b j * (l₂ j : ℝ) := fun j ↦ by
        simpa using congrFun (congrArg WithLp.ofLp (congrArg Prod.snd hp)) j
      ext j
      · exact Int.cast_injective (mul_left_cancel₀ (ha j) (h1 j))
      · exact Int.cast_injective (mul_left_cancel₀ (hb j) (h2 j)),
    by
      rintro ⟨⟨x, ω⟩, hxω⟩
      obtain ⟨⟨k, hk⟩, ⟨l, hl⟩⟩ := mem_productLattice_iff.mp hxω
      exact ⟨(k, l), Subtype.ext (Prod.ext hk.symm hl.symm)⟩⟩

private lemma productLatticeEquiv_val {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j, a j ≠ 0) (hb : ∀ j, b j ≠ 0) (kl : (Fin d → ℤ) × (Fin d → ℤ)) :
    (productLatticeEquiv ha hb kl :
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) =
      (WithLp.toLp 2 (fun j ↦ a j * (kl.1 j : ℝ)),
        WithLp.toLp 2 (fun j ↦ b j * (kl.2 j : ℝ))) :=
  rfl

/-- Proposition (`prop:tensor_duals`, `Lp` level): the `d`-fold tensor product of one-dimensional
dual Gabor window pairs generates dual Gabor frames over the separable product lattice
`productLattice a b`. -/
theorem tensor_dual_gabor_lp {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j : Fin d, 0 < a j) (hb : ∀ j : Fin d, 0 < b j)
    {g γ : Fin d → Lp ℂ 2 (volume : Measure ℝ)}
    (hdual : ∀ j : Fin d, Gabor.IsDualGaborWindowLp (g j) (γ j) (a j) (b j)) :
    IsDualGaborLp (tensorProductLp g) (tensorProductLp γ) (productLattice a b) := by
  rw [isDualGaborLp_iff]
  let σ := productLatticeEquiv (fun j ↦ (ha j).ne') (fun j ↦ (hb j).ne')
  refine (InnerProductSpace.isDualFrame_comp_equiv_iff σ).mp ?_
  have hcomp :
      ∀ (w : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
        gaborSystemLp w (productLattice a b) ∘ σ =
          fun kl : (Fin d → ℤ) × (Fin d → ℤ) ↦
            Gabor.Euclidean.timeFreqShiftLp
              (WithLp.toLp 2 (fun j ↦ a j * (kl.1 j : ℝ)) : EuclideanSpace ℝ (Fin d))
              (WithLp.toLp 2 (fun j ↦ b j * (kl.2 j : ℝ)) : EuclideanSpace ℝ (Fin d)) w := by
    intro w
    ext kl
    simp only [Function.comp_apply, gaborSystemLp_apply]
    rw [productLatticeEquiv_val]
  exact (congrArg₂ (InnerProductSpace.IsDualFrame ℂ)
    (hcomp (tensorProductLp g)) (hcomp (tensorProductLp γ))).mpr
    (isDualFrame_tensorProductLp_pi a b g γ hdual)

/-- Proposition (`prop:tensor_duals`, pointwise function level): if `(g j, γ j)` are
one-dimensional dual Gabor windows for `(a j, b j)` with `a j, b j > 0`, then
`tensorProductFun g` and `tensorProductFun γ` belong to `L²(ℝᵈ, ℂ)` and generate dual Gabor
frames over `productLattice a b`. -/
theorem tensor_dual_gabor {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j : Fin d, 0 < a j) (hb : ∀ j : Fin d, 0 < b j)
    {g γ : Fin d → ℝ → ℂ}
    (hdual : ∀ j : Fin d, Gabor.IsDualGaborWindow (g j) (γ j) (a j) (b j)) :
    ∃ (hg : MemLp (tensorProductFun g) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (hγ : MemLp (tensorProductFun γ) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsDualGaborLp (hg.toLp (tensorProductFun g)) (hγ.toLp (tensorProductFun γ))
        (productLattice a b) := by
  have hmem_g : ∀ j : Fin d, MemLp (g j) 2 (volume : Measure ℝ) := fun j ↦
    ((Gabor.isDualGaborWindow_iff.mp (hdual j)).1)
  have hmem_γ : ∀ j : Fin d, MemLp (γ j) 2 (volume : Measure ℝ) := fun j ↦
    (Gabor.isDualGaborWindow_iff.mp (hdual j)).2.choose
  have hdual_lp : ∀ j : Fin d,
      Gabor.IsDualGaborWindowLp ((hmem_g j).toLp (g j)) ((hmem_γ j).toLp (γ j)) (a j) (b j) :=
    fun j ↦ (Gabor.isDualGaborWindow_iff.mp (hdual j)).2.choose_spec
  refine ⟨memLp_tensorProductFun hmem_g, memLp_tensorProductFun hmem_γ, ?_⟩
  rw [← tensorProductLp_toLp hmem_g, ← tensorProductLp_toLp hmem_γ]
  exact tensor_dual_gabor_lp ha hb hdual_lp

/-- A finite tensor product of compactly supported functions has compact support. -/
theorem hasCompactSupport_tensorProductFun {d : ℕ} {g : Fin d → ℝ → ℂ}
    (hg : ∀ j : Fin d, HasCompactSupport (g j)) :
    HasCompactSupport (tensorProductFun g) := by
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) ''
      (Set.pi Set.univ fun j : Fin d ↦ tsupport (g j))
  have hK : IsCompact K :=
    (isCompact_univ_pi fun j ↦ (hg j).isCompact).image
      (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ))
  refine HasCompactSupport.of_support_subset_isCompact hK ?_
  intro x hx
  refine ⟨WithLp.ofLp x, ?_, rfl⟩
  intro j _
  have hne : g j (x j) ≠ 0 := by
    intro h0
    apply hx
    simp only [tensorProductFun_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ j) h0
  exact subset_tsupport (g j) hne

/-- A finite tensor product of smooth functions is smooth. -/
theorem contDiff_tensorProductFun {d : ℕ} {g : Fin d → ℝ → ℂ}
    (hg : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (g j)) :
    ContDiff ℝ (⊤ : ℕ∞) (tensorProductFun g) := by
  have heq : tensorProductFun g =
      ∏ j : Fin d, fun x : EuclideanSpace ℝ (Fin d) ↦ g j (x j) := by
    ext x
    simp [tensorProductFun_apply]
  rw [heq]
  refine Finset.prod_induction _ (fun f ↦ ContDiff ℝ (⊤ : ℕ∞) f)
    (fun _ _ hf₁ hf₂ ↦ hf₁.mul hf₂) contDiff_const fun j _ ↦ ?_
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff
  exact (hg j).comp hproj

/-- Proposition (`prop:tensor_duals`, smooth compactly supported case): if each `(g j, γ j)` is
a one-dimensional dual Gabor window pair for `(a j, b j)` with `g j, γ j ∈ C_c^∞(ℝ)`, then
their tensor products generate dual Gabor frames over `productLattice a b` and belong to
`C_c^∞(ℝᵈ)`. -/
theorem tensor_dual_gabor_smooth_compactSupport {d : ℕ} {a b : Fin d → ℝ}
    (ha : ∀ j : Fin d, 0 < a j) (hb : ∀ j : Fin d, 0 < b j)
    {g γ : Fin d → ℝ → ℂ}
    (hdual : ∀ j : Fin d, Gabor.IsDualGaborWindow (g j) (γ j) (a j) (b j))
    (hcg : ∀ j : Fin d, HasCompactSupport (g j))
    (hcγ : ∀ j : Fin d, HasCompactSupport (γ j))
    (hsg : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (g j))
    (hsγ : ∀ j : Fin d, ContDiff ℝ (⊤ : ℕ∞) (γ j)) :
    (∃ (hg : MemLp (tensorProductFun g) 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (hγ : MemLp (tensorProductFun γ) 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IsDualGaborLp (hg.toLp (tensorProductFun g)) (hγ.toLp (tensorProductFun γ))
        (productLattice a b)) ∧
    HasCompactSupport (tensorProductFun g) ∧
    HasCompactSupport (tensorProductFun γ) ∧
    ContDiff ℝ (⊤ : ℕ∞) (tensorProductFun g) ∧
    ContDiff ℝ (⊤ : ℕ∞) (tensorProductFun γ) :=
  ⟨tensor_dual_gabor ha hb hdual,
    hasCompactSupport_tensorProductFun hcg,
    hasCompactSupport_tensorProductFun hcγ,
    contDiff_tensorProductFun hsg,
    contDiff_tensorProductFun hsγ⟩

end TensorDualGabor

end Papers.arxiv_2606_09300
