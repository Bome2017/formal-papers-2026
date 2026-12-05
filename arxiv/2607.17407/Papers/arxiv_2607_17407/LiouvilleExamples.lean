module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Azuaje, Juan Carlos Marrero, Edith
   Padrón, "Fouling maps and polynomial first integrals from symmetric tensor fields",
   arXiv:2607.17407 (v2), https://arxiv.org/abs/2607.17407. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17407.LiouvilleFouling
public import TauCeti.Geometry.Manifold.Diffeomorph.Cotangent

import TauCeti.Geometry.Manifold.DifferentialForm.Interior
import TauCeti.Geometry.Manifold.DifferentialForm.Naturality
import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Lift

/-!
# Section 7 Liouville Fouling Map, First Integrals, and Functional Independence

This module formalizes the polynomial fouling map, coordinate formula, pullback correspondence on
`M = liouvilleOpen`, trace first integrals `f₁` and `f₂`, functional independence, and verified
Section 7 formalization-note counterexamples (`ReebCosy.tex`, lines 1534–1620,
`arXiv:2607.17407v2`):

1. **Momentum coordinates & fiberwise evaluation**: `pu`, `pv`, `halfPlaneSymmTensor_snoc`,
   `halfPlaneSymmTensor_repeat{1,2,3}`, and coordinate evaluations of `bundleMapOfTensor` on
   `liouvilleT1`, `liouvilleT3`, and `♯(A₀ du + B₀ dv)`.
2. **Polynomial fouling maps `liouvilleFoulingMap` & `liouvilleVecFoulingMap`**:
   coordinate formulas (`ReebCosy.tex`, lines 1579–1585), `isFoulingMap_liouvilleFoulingMap_iff`
   (`∂_u B₀ - ∂_v A₀ = 0`), `isFoulingMap_liouvilleVecFoulingMap_iff`
   (`B₀ + u (∂_u B₀ - ∂_v A₀) = 0`, lines 1571–1574 & 1585), Hamiltonian correspondence
   `halfPlaneHamiltonian (Φ_* α) = H_M α`, and cotangent-lift transport to `T* liouvilleOpen`.
3. **Trace first integrals & functional independence**:
   `trace_liouvilleFoulingMap_one` (`2 a₁ + 8 a₃ H`), `trace_liouvilleFoulingMap_two`
   (`2 f₂`), first-integral / Poisson-commutation theorems, and functional independence of
   `(f₁, f₂)` for `a₃ ≠ 0` on the open dense set `liouvilleIndepOpenSet` (line 1620).
4. **Verified Section 7 formalization-note counterexamples** (standard Lean axioms only):
   - `erratum_sec7_T0_L1581_L1585`: `A₀ = 0, B₀ = u⁻¹` satisfies `B₀ + u (∂_u B₀ - ∂_v A₀) = 0`,
     yet the printed L1581–1582 map `liouvilleFoulingMap` (missing `u / 2` on `A₀, B₀`) is NOT a
     fouling map, whereas `liouvilleVecFoulingMap` (restoring `u / 2`) IS a fouling map.
   - `erratum_sec7_f1_L1589`: `Tr(L_{Ψ_T}) = 2 (a₁ + 4 a₃ H) ≠ a₁ + 4 a₃ H` (missing factor `2`,
     `ReebCosy.tex`, lines 1589–1593).
   - `erratum_sec7_f2_L1596`: `Tr(L_{Ψ_T}^2) = 2 f₂ ≠ f₂` (missing factor `2`,
     `ReebCosy.tex`, lines 1596–1619).
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17407

open Bundle Filter Function Set Manifold TauCeti TopologicalSpace VectorField
open SmoothForm (degreeOneEquiv evalVectorField_apply)
open ContravariantTensor (isSymmetric_iff)
open ContMDiffSection (vectorFieldDerivation_apply_apply)
open scoped ContDiff Manifold Topology

local notation "E2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
local notation "I2cot" =>
  ModelWithCorners.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    𝓘(ℝ, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
local notation "𝒯M'" => ContravariantTensor I2 halfPlaneOpen

/-! ### Momentum coordinates and fiberwise tensor evaluations on `T* M'` -/

section MomentumAndTensorEval

/-- First momentum coordinate function `p_u(α) = α(∂_u)` on `T* M'`. -/
def pu : C^∞⟮I2cot, CotangentBundle I2 halfPlaneOpen; ℝ⟯ :=
  linearFunction coordVecU

/-- Second momentum coordinate function `p_v(α) = α(∂_v)` on `T* M'`. -/
def pv : C^∞⟮I2cot, CotangentBundle I2 halfPlaneOpen; ℝ⟯ :=
  linearFunction coordVecV

theorem pu_def : pu = linearFunction coordVecU := by rfl
theorem pv_def : pv = linearFunction coordVecV := by rfl

@[simp] theorem pu_apply (α : CotangentBundle I2 halfPlaneOpen) :
    pu α = α.2 (coordVecU α.proj) := linearFunction_apply coordVecU α
@[simp] theorem pv_apply (α : CotangentBundle I2 halfPlaneOpen) :
    pv α = α.2 (coordVecV α.proj) := linearFunction_apply coordVecV α

theorem pu_bundleMapOverId_apply (Ψ : BundleMapOverId I2 halfPlaneOpen)
    (α : CotangentBundle I2 halfPlaneOpen) : pu (Ψ α) = Ψ.fiberMap α (coordVecU α.proj) := by
  rw [pu_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem pv_bundleMapOverId_apply (Ψ : BundleMapOverId I2 halfPlaneOpen)
    (α : CotangentBundle I2 halfPlaneOpen) : pv (Ψ α) = Ψ.fiberMap α (coordVecV α.proj) := by
  rw [pv_apply, BundleMapOverId.proj_apply, BundleMapOverId.snd_apply]

theorem halfPlaneMetric_coordVecU (p : halfPlaneOpen) :
    halfPlaneMetric p (coordVecU p) = (p.1 0 / 2) • degreeOneEquiv coordFormU p := by
  ext v
  rw [halfPlaneMetric_apply, smul_apply, smul_eq_mul, degreeOneEquiv_coordFormU,
    coordVecU_ofLp_zero, coordVecU_ofLp_one]; ring

theorem halfPlaneMetric_coordVecV (p : halfPlaneOpen) :
    halfPlaneMetric p (coordVecV p) = (p.1 0 / 2) • degreeOneEquiv coordFormV p := by
  ext v
  rw [halfPlaneMetric_apply, smul_apply, smul_eq_mul, degreeOneEquiv_coordFormV,
    coordVecV_ofLp_zero, coordVecV_ofLp_one]; ring

private theorem halfPlaneSymmTensor_zero (c : Fin 1 → C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (p : halfPlaneOpen) (ξ : Fin 0 → TangentSpace I2 p →L[ℝ] ℝ) :
    halfPlaneSymmTensor c p ξ = c 0 p := by
  have hu : (Finset.univ : Finset (Finset (Fin 0))) = {∅} := by
    ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; ext i; exact Fin.elim0 i
  rw [halfPlaneSymmTensor_apply, hu, Finset.sum_singleton]
  have h0 : (⟨(∅ : Finset (Fin 0)).card,
      Nat.lt_succ_of_le ((∅ : Finset (Fin 0)).card_le_univ.trans_eq (Fintype.card_fin 0))⟩ :
      Fin 1) = 0 := rfl
  rw [h0, Fintype.prod_empty, mul_one]

theorem halfPlaneSymmTensor_snoc {k : ℕ} (c : Fin (k + 2) → C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (p : halfPlaneOpen) (ξ : Fin k → TangentSpace I2 p →L[ℝ] ℝ)
    (η : TangentSpace I2 p →L[ℝ] ℝ) :
    halfPlaneSymmTensor c p (Fin.snoc (α := fun _ ↦ TangentSpace I2 p →L[ℝ] ℝ) ξ η) =
      halfPlaneSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val, by omega⟩) p ξ * η (coordVecU p) +
        halfPlaneSymmTensor (fun m : Fin (k + 1) ↦ c ⟨m.val + 1, by omega⟩) p ξ *
          η (coordVecV p) := by
  rw [halfPlaneSymmTensor_apply, halfPlaneSymmTensor_apply, halfPlaneSymmTensor_apply,
    Finset.sum_mul, Finset.sum_mul]
  let e : Fin k ↪ Fin (k + 1) := ⟨Fin.castSucc, Fin.castSucc_injective k⟩
  let ξs := Fin.snoc (α := fun _ ↦ TangentSpace I2 p →L[ℝ] ℝ) ξ η
  have hnot_last : ∀ t : Finset (Fin k), Fin.last k ∉ t.map e := fun t ht ↦ by
    rcases Finset.mem_map.mp ht with ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
  have hsplit := (Finset.sum_filter_add_sum_filter_not
    (Finset.univ : Finset (Finset (Fin (k + 1)))) (fun s ↦ Fin.last k ∉ s)
    (fun s ↦ c ⟨s.card, Nat.lt_succ_of_le (s.card_le_univ.trans_eq (Fintype.card_fin _))⟩ p *
      ∏ j : Fin (k + 1), if j ∈ s then ξs j (coordVecV p) else ξs j (coordVecU p))).symm
  rw [hsplit]; congr 1
  · refine (Finset.sum_bij (fun t _ ↦ t.map e)
      (fun t _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_last t⟩)
      (fun _ _ _ _ h ↦ Finset.map_injective e h) (fun s hs ↦ ?_) fun t _ ↦ ?_).symm
    · refine ⟨s.preimage e e.injective.injOn, Finset.mem_univ _, ?_⟩
      ext j; refine Fin.lastCases
        (by simp [(Finset.mem_filter.mp hs).2, hnot_last]) (fun i ↦ by simp [e]) j
    · rw [Fin.prod_univ_castSucc, show ξs (Fin.last k) = η from Fin.snoc_last _ _]
      simp only [hnot_last t, ↓reduceIte]
      have hp : (∏ i : Fin k, if Fin.castSucc i ∈ t.map e then
          ξs (Fin.castSucc i) (coordVecV p) else ξs (Fin.castSucc i) (coordVecU p)) =
          ∏ i : Fin k, if i ∈ t then ξ i (coordVecV p) else ξ i (coordVecU p) :=
        Finset.prod_congr rfl fun i _ ↦ by
          simp [e, show ξs (Fin.castSucc i) = ξ i from Fin.snoc_castSucc _ _ _]
      have hcard : t.card ≤ k := t.card_le_univ.trans_eq (Fintype.card_fin k)
      have hc : c ⟨t.card, by omega⟩ p =
          c ⟨(t.map e).card,
            Nat.lt_succ_of_le ((t.map e).card_le_univ.trans_eq (Fintype.card_fin (k + 1)))⟩ p :=
        congrArg (fun m ↦ c m p) (Fin.ext (by simp [Finset.card_map]))
      rw [hp, hc]; ring
  · refine (Finset.sum_bij (fun t _ ↦ insert (Fin.last k) (t.map e))
      (fun t _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, not_not.mpr (Finset.mem_insert_self _ _)⟩)
      (fun t₁ _ t₂ _ h ↦ Finset.map_injective e ?_) (fun s hs ↦ ?_) fun t _ ↦ ?_).symm
    · have h1 := Finset.erase_insert (hnot_last t₁); have h2 := Finset.erase_insert (hnot_last t₂)
      rw [h, h2] at h1; exact h1.symm
    · refine ⟨s.preimage e e.injective.injOn, Finset.mem_univ _, ?_⟩
      have hlast : Fin.last k ∈ s := not_not.mp (Finset.mem_filter.mp hs).2
      ext j; refine Fin.lastCases (by simp [hlast]) (fun i ↦ by simp [e, Fin.castSucc_ne_last]) j
    · rw [Fin.prod_univ_castSucc, show ξs (Fin.last k) = η from Fin.snoc_last _ _]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      have hp : (∏ i : Fin k, if Fin.castSucc i ∈ insert (Fin.last k) (t.map e) then
          ξs (Fin.castSucc i) (coordVecV p) else ξs (Fin.castSucc i) (coordVecU p)) =
          ∏ i : Fin k, if i ∈ t then ξ i (coordVecV p) else ξ i (coordVecU p) :=
        Finset.prod_congr rfl fun i _ ↦ by
          simp [e, Fin.castSucc_ne_last,
            show ξs (Fin.castSucc i) = ξ i from Fin.snoc_castSucc _ _ _]
      have hcard : t.card ≤ k := t.card_le_univ.trans_eq (Fintype.card_fin k)
      have hc : c ⟨t.card + 1, by omega⟩ p =
          c ⟨(insert (Fin.last k) (t.map e)).card,
            Nat.lt_succ_of_le ((insert (Fin.last k) (t.map e)).card_le_univ.trans_eq
              (Fintype.card_fin (k + 1)))⟩ p :=
        congrArg (fun m ↦ c m p) (Fin.ext (by
          simp [Finset.card_insert_of_notMem (hnot_last t), Finset.card_map]))
      rw [hp, hc]; ring

theorem halfPlaneSymmTensor_repeat1 (A B : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (α : CotangentBundle I2 halfPlaneOpen) :
    halfPlaneSymmTensor ![A, B] α.proj (fun _ : Fin 1 ↦ α.2) =
      A α.proj * pu α + B α.proj * pv α := by
  have hs : (fun _ : Fin 1 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I2 α.proj →L[ℝ] ℝ) Fin.elim0 α.2 :=
    funext fun j ↦ by fin_cases j; simp [Fin.snoc]
  rw [hs, halfPlaneSymmTensor_snoc, halfPlaneSymmTensor_zero, halfPlaneSymmTensor_zero,
    ← pu_apply, ← pv_apply]; rfl

theorem halfPlaneSymmTensor_repeat2 (A B C : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (α : CotangentBundle I2 halfPlaneOpen) :
    halfPlaneSymmTensor ![A, B, C] α.proj (fun _ : Fin 2 ↦ α.2) =
      A α.proj * pu α ^ 2 + 2 * B α.proj * pu α * pv α + C α.proj * pv α ^ 2 := by
  have hs : (fun _ : Fin 2 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I2 α.proj →L[ℝ] ℝ) (fun _ : Fin 1 ↦ α.2) α.2 :=
    funext fun j ↦ by fin_cases j <;> simp [Fin.snoc]
  rw [hs, halfPlaneSymmTensor_snoc,
    show (fun m : Fin 2 ↦ ![A, B, C] ⟨m.val, by omega⟩) = ![A, B] from
      funext fun m ↦ by fin_cases m <;> rfl,
    show (fun m : Fin 2 ↦ ![A, B, C] ⟨m.val + 1, by omega⟩) = ![B, C] from
      funext fun m ↦ by fin_cases m <;> rfl,
    halfPlaneSymmTensor_repeat1, halfPlaneSymmTensor_repeat1, ← pu_apply, ← pv_apply]; ring

theorem halfPlaneSymmTensor_repeat3 (A B C D : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (α : CotangentBundle I2 halfPlaneOpen) :
    halfPlaneSymmTensor ![A, B, C, D] α.proj (fun _ : Fin 3 ↦ α.2) =
      A α.proj * pu α ^ 3 + 3 * B α.proj * pu α ^ 2 * pv α +
        3 * C α.proj * pu α * pv α ^ 2 + D α.proj * pv α ^ 3 := by
  have hs : (fun _ : Fin 3 ↦ α.2) =
      Fin.snoc (α := fun _ ↦ TangentSpace I2 α.proj →L[ℝ] ℝ) (fun _ : Fin 2 ↦ α.2) α.2 :=
    funext fun j ↦ by fin_cases j <;> simp [Fin.snoc]
  rw [hs, halfPlaneSymmTensor_snoc,
    show (fun m : Fin 3 ↦ ![A, B, C, D] ⟨m.val, by omega⟩) = ![A, B, C] from
      funext fun m ↦ by fin_cases m <;> rfl,
    show (fun m : Fin 3 ↦ ![A, B, C, D] ⟨m.val + 1, by omega⟩) = ![B, C, D] from
      funext fun m ↦ by fin_cases m <;> rfl,
    halfPlaneSymmTensor_repeat2, halfPlaneSymmTensor_repeat2, ← pu_apply, ← pv_apply]; ring

private theorem dU_vecU (p : halfPlaneOpen) : degreeOneEquiv coordFormU p (coordVecU p) = 1 :=
  (evalVectorField_apply coordFormU coordVecU p).symm.trans (evalVectorField_coordFormU_coordVecU p)
private theorem dU_vecV (p : halfPlaneOpen) : degreeOneEquiv coordFormU p (coordVecV p) = 0 :=
  (evalVectorField_apply coordFormU coordVecV p).symm.trans (evalVectorField_coordFormU_coordVecV p)
private theorem dV_vecU (p : halfPlaneOpen) : degreeOneEquiv coordFormV p (coordVecU p) = 0 :=
  (evalVectorField_apply coordFormV coordVecU p).symm.trans (evalVectorField_coordFormV_coordVecU p)
private theorem dV_vecV (p : halfPlaneOpen) : degreeOneEquiv coordFormV p (coordVecV p) = 1 :=
  (evalVectorField_apply coordFormV coordVecV p).symm.trans (evalVectorField_coordFormV_coordVecV p)

theorem sharpOneForm_halfPlane_bundleMap_pu_pv (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (α : CotangentBundle I2 halfPlaneOpen) :
    let Ψ₀ := bundleMapOfTensor halfPlaneMetric
      (ofVectorField (sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV)))
    pu (Ψ₀ α) = A₀ α.proj ∧ pv (Ψ₀ α) = B₀ α.proj := by
  intro Ψ₀
  refine ⟨?_, ?_⟩
  · rw [pu_bundleMapOverId_apply, sharpOneForm_halfPlane_fiberMap, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, dU_vecU, dV_vecU]
    ring
  · rw [pv_bundleMapOverId_apply, sharpOneForm_halfPlane_fiberMap, add_apply, smul_apply,
      smul_apply, smul_eq_mul, smul_eq_mul, dU_vecV, dV_vecV]
    ring

theorem halfPlane_deg1_tensor_bundleMap_pu_pv (A₁ B₁ C₁ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (α : CotangentBundle I2 halfPlaneOpen) :
    pu (bundleMapOfTensor halfPlaneMetric (halfPlaneSymmTensor1 A₁ B₁ C₁) α) =
        (α.proj.1 0 / 2) * (A₁ α.proj * pu α + B₁ α.proj * pv α) ∧
      pv (bundleMapOfTensor halfPlaneMetric (halfPlaneSymmTensor1 A₁ B₁ C₁) α) =
        (α.proj.1 0 / 2) * (B₁ α.proj * pu α + C₁ α.proj * pv α) := by
  have hc0 : (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val, by omega⟩) = ![A₁, B₁] :=
    funext fun m ↦ by fin_cases m <;> rfl
  have hc1 : (fun m : Fin 2 ↦ ![A₁, B₁, C₁] ⟨m.val + 1, by omega⟩) = ![B₁, C₁] :=
    funext fun m ↦ by fin_cases m <;> rfl
  refine ⟨?_, ?_⟩
  · rw [pu_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, halfPlaneSymmTensor1_def,
      halfPlaneMetric_coordVecU, halfPlaneSymmTensor_snoc]
    simp only [hc0, hc1, halfPlaneSymmTensor_repeat1, smul_apply, smul_eq_mul, dU_vecU, dU_vecV]
    norm_num [Nat.factorial]; ring
  · rw [pv_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, halfPlaneSymmTensor1_def,
      halfPlaneMetric_coordVecV, halfPlaneSymmTensor_snoc]
    simp only [hc0, hc1, halfPlaneSymmTensor_repeat1, smul_apply, smul_eq_mul, dV_vecU, dV_vecV]
    norm_num [Nat.factorial]; ring

theorem halfPlane_deg3_tensor_bundleMap_pu_pv
    (A₃ B₃ C₃ D₃ F₃ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (α : CotangentBundle I2 halfPlaneOpen) :
    pu (bundleMapOfTensor halfPlaneMetric (halfPlaneSymmTensor3 A₃ B₃ C₃ D₃ F₃) α) =
        (α.proj.1 0 / 12) * (A₃ α.proj * pu α ^ 3 + 3 * B₃ α.proj * pu α ^ 2 * pv α +
          3 * C₃ α.proj * pu α * pv α ^ 2 + D₃ α.proj * pv α ^ 3) ∧
      pv (bundleMapOfTensor halfPlaneMetric (halfPlaneSymmTensor3 A₃ B₃ C₃ D₃ F₃) α) =
        (α.proj.1 0 / 12) * (B₃ α.proj * pu α ^ 3 + 3 * C₃ α.proj * pu α ^ 2 * pv α +
          3 * D₃ α.proj * pu α * pv α ^ 2 + F₃ α.proj * pv α ^ 3) := by
  have hc0 : (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val, by omega⟩) = ![A₃, B₃, C₃, D₃] :=
    funext fun m ↦ by fin_cases m <;> rfl
  have hc1 : (fun m : Fin 4 ↦ ![A₃, B₃, C₃, D₃, F₃] ⟨m.val + 1, by omega⟩) =
      ![B₃, C₃, D₃, F₃] :=
    funext fun m ↦ by fin_cases m <;> rfl
  refine ⟨?_, ?_⟩
  · rw [pu_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, halfPlaneSymmTensor3_def,
      halfPlaneMetric_coordVecU, halfPlaneSymmTensor_snoc]
    simp only [hc0, hc1, halfPlaneSymmTensor_repeat3, smul_apply, smul_eq_mul, dU_vecU, dU_vecV]
    norm_num [Nat.factorial]; ring
  · rw [pv_bundleMapOverId_apply, bundleMapOfTensor_fiberMap_apply, halfPlaneSymmTensor3_def,
      halfPlaneMetric_coordVecV, halfPlaneSymmTensor_snoc]
    simp only [hc0, hc1, halfPlaneSymmTensor_repeat3, smul_apply, smul_eq_mul, dV_vecU, dV_vecV]
    norm_num [Nat.factorial]; ring

theorem liouvilleT1_bundleMap_pu_pv (a₁ a₃ : ℝ) (α : CotangentBundle I2 halfPlaneOpen) :
    let u := α.proj.1 0
    let v := α.proj.1 1
    pu (bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) α) =
        (a₁ / 2 + 6 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2) * pu α + (2 * a₃ * u * v) * pv α ∧
      pv (bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) α) =
        (2 * a₃ * u * v) * pu α + (a₁ / 2 + 2 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2) * pv α := by
  have hu : α.proj.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2).ne'
  rw [liouvilleT1_def]
  have h := halfPlane_deg1_tensor_bundleMap_pu_pv
    (liouvilleT1A a₁ a₃) (liouvilleT1B a₃) (liouvilleT1C a₁ a₃) α
  simp only [liouvilleT1A_apply, liouvilleT1B_apply, liouvilleT1C_apply] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩ <;> · field_simp [hu]; ring

theorem liouvilleT3_bundleMap_pu_pv (a₃ : ℝ) (α : CotangentBundle I2 halfPlaneOpen) :
    pu (bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃) α) =
        (a₃ / α.proj.1 0) * (pu α ^ 2 + pv α ^ 2) * pu α ∧
      pv (bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃) α) =
        (a₃ / α.proj.1 0) * (pu α ^ 2 + pv α ^ 2) * pv α := by
  have hu : α.proj.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2).ne'
  rw [liouvilleT3_def]
  have h := halfPlane_deg3_tensor_bundleMap_pu_pv
    ((12 * a₃) • invCoordUSq) 0 ((4 * a₃) • invCoordUSq) 0 ((12 * a₃) • invCoordUSq) α
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, ContMDiffMap.coe_zero, Pi.zero_apply,
    invCoordUSq_apply, smul_eq_mul] at h
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩ <;> · field_simp [hu]; ring

end MomentumAndTensorEval

/-! ### Section 7 polynomial fouling map and correspondence with `liouvilleOpen` -/

section LiouvilleFoulingMapAndCorrespondence

/-- Section 7 polynomial bundle map `Ψ_T` on `T* M'` (`ReebCosy.tex`, lines 1579–1585),
with degree-0 part `T₀ = ♯(A₀ du + B₀ dv)`, `T₁ = liouvilleT1 a₁ a₃`, `T₂ = 0`, and
`T₃ = liouvilleT3 a₃`. -/
def liouvilleFoulingMap (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) :
    BundleMapOverId I2 halfPlaneOpen :=
  bundleMapOfTensor halfPlaneMetric
      (ofVectorField (sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV))) +
    bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) +
    bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃)

theorem liouvilleFoulingMap_def (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) :
    liouvilleFoulingMap A₀ B₀ a₁ a₃ =
      bundleMapOfTensor halfPlaneMetric
          (ofVectorField (sharpOneForm halfPlaneMetric (A₀ • coordFormU + B₀ • coordFormV))) +
        bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) +
        bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃) := by rfl

/-- Explicit momentum coordinate formula for `Ψ_T(u, v, p_u, p_v) = (u, v, P_u, P_v)`
(`ReebCosy.tex`, lines 1580–1582). -/
theorem liouvilleFoulingMap_apply (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) :
    let Ψ := liouvilleFoulingMap A₀ B₀ a₁ a₃
    let u := α.proj.1 0
    let v := α.proj.1 1
    (Ψ α).proj = α.proj ∧
      pu (Ψ α) = A₀ α.proj + (a₁ / 2 + 6 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2) * pu α +
        (2 * a₃ * u * v) * pv α + (a₃ / u) * (pu α ^ 2 + pv α ^ 2) * pu α ∧
      pv (Ψ α) = B₀ α.proj + (2 * a₃ * u * v) * pu α +
        (a₁ / 2 + 2 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2) * pv α +
        (a₃ / u) * (pu α ^ 2 + pv α ^ 2) * pv α := by
  intro Ψ u v
  have h0 := sharpOneForm_halfPlane_bundleMap_pu_pv A₀ B₀ α
  have h1 := liouvilleT1_bundleMap_pu_pv a₁ a₃ α
  have h3 := liouvilleT3_bundleMap_pu_pv a₃ α
  refine ⟨BundleMapOverId.proj_apply Ψ α, ?_, ?_⟩
  · dsimp only [Ψ]
    rw [pu_bundleMapOverId_apply, liouvilleFoulingMap_def, BundleMapOverId.add_fiberMap,
      BundleMapOverId.add_fiberMap, add_apply, add_apply, ← pu_bundleMapOverId_apply,
      ← pu_bundleMapOverId_apply, ← pu_bundleMapOverId_apply, h0.1, h1.1, h3.1]
    ring
  · dsimp only [Ψ]
    rw [pv_bundleMapOverId_apply, liouvilleFoulingMap_def, BundleMapOverId.add_fiberMap,
      BundleMapOverId.add_fiberMap, add_apply, add_apply, ← pv_bundleMapOverId_apply,
      ← pv_bundleMapOverId_apply, ← pv_bundleMapOverId_apply, h0.2, h1.2, h3.2]
    ring

private theorem halfPlaneHamiltonian_eq_mechanical :
    halfPlaneHamiltonian = mechanicalHamiltonian halfPlaneMetric halfPlanePotential := by
  ext α
  rw [halfPlaneHamiltonian_apply, mechanicalHamiltonian_apply, dualMetric_halfPlaneMetric_apply,
    halfPlanePotential_apply]
  ring

private theorem bundleMapOfTensor_zero_hp {k : ℕ} :
    bundleMapOfTensor halfPlaneMetric (0 : 𝒯M' (k + 1)) = 0 := by
  ext α v
  simp [BundleMapOverId.zero_fiberMap]

private theorem isSymmetric_zero_hp {k : ℕ} : (0 : 𝒯M' k).IsSymmetric := by
  rw [isSymmetric_iff]; intro p σ ξ; simp

private theorem contractFirst_zero_hp {k : ℕ} (θ : SmoothForm I2 halfPlaneOpen ℝ 1) :
    contractFirst θ (0 : 𝒯M' (k + 1)) = 0 := by
  ext p ξ; simp

private theorem foulingObstruction_zero_hp :
    foulingObstruction halfPlaneMetric (0 : 𝒯M' 3) = 0 :=
  (foulingObstruction_three_eq_zero_iff isSymmetric_zero_hp).mpr rfl

private theorem isFoulingMap_liouville_deg0_iff (T₀ : 𝒯M' 1) (a₁ a₃ : ℝ) :
    IsFoulingMap halfPlaneHamiltonian
        (bundleMapOfTensor halfPlaneMetric T₀ +
          bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) +
          bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃)) ↔
      foulingObstruction halfPlaneMetric T₀ = 0 := by
  let T : (k : ℕ) → 𝒯M' (k + 1)
    | 0 => T₀ | 1 => liouvilleT1 a₁ a₃ | 2 => 0 | 3 => liouvilleT3 a₃ | _ + 4 => 0
  have hT : ∀ k ≤ 3, (T k).IsSymmetric := fun k hk ↦ by
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
    · exact ContravariantTensor.isSymmetric_of_le_one le_rfl _
    · exact isSymmetric_liouvilleT1 a₁ a₃
    · exact isSymmetric_zero_hp
    · exact isSymmetric_liouvilleT3 a₃
  have hsum : ∑ k ∈ Finset.range (3 + 1), bundleMapOfTensor halfPlaneMetric (T k) =
      bundleMapOfTensor halfPlaneMetric T₀ +
        bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) +
        bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp [T]; rw [bundleMapOfTensor_zero_hp, add_zero]
  rw [halfPlaneHamiltonian_eq_mechanical, ← hsum,
    isFoulingMap_poly_iff halfPlaneMetric (by omega : 1 ≤ 3) T hT halfPlanePotential]
  refine ⟨fun ⟨hrec, _, _⟩ ↦ by simpa [T, contractFirst_zero_hp] using hrec 0 (by omega),
    fun h0 ↦ ⟨fun k hk ↦ ?_, ⟨(foulingObstruction_four_eq_zero_iff (isSymmetric_liouvilleT3 a₃)).mpr
      ⟨a₃, rfl⟩, foulingObstruction_zero_hp⟩, isClosed_flat_contractFirst_liouvilleT1 a₁ a₃⟩⟩
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
  · simpa [T, contractFirst_zero_hp] using h0
  · exact foulingObstruction_liouvilleT1_eq_contractFirst a₁ a₃

/-- Characterization of when `liouvilleFoulingMap A₀ B₀ a₁ a₃` is a fouling map for
`halfPlaneHamiltonian` (`ReebCosy.tex`, lines 1579–1585): iff `∂_u B₀ - ∂_v A₀ = 0`. -/
theorem isFoulingMap_liouvilleFoulingMap_iff (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap halfPlaneHamiltonian (liouvilleFoulingMap A₀ B₀ a₁ a₃) ↔
      partialU B₀ - partialV A₀ = 0 := by
  rw [liouvilleFoulingMap_def, isFoulingMap_liouville_deg0_iff,
    foulingObstruction_sharpOneForm_halfPlane_eq_zero_iff]

/-- Section 7 degree-3 polynomial bundle map `Ψ_T` on `T* M'` using the vector field
`T₀ = A₀ ∂_u + B₀ ∂_v` (`ReebCosy.tex`, lines 1571–1574 & 1579–1585), whose degree-0 part
`♭(T₀) = (u / 2) A₀ du + (u / 2) B₀ dv` restores the metric factor `u / 2`. -/
def liouvilleVecFoulingMap (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) :
    BundleMapOverId I2 halfPlaneOpen :=
  bundleMapOfTensor halfPlaneMetric (ofVectorField (A₀ • coordVecU + B₀ • coordVecV)) +
    bundleMapOfTensor halfPlaneMetric (liouvilleT1 a₁ a₃) +
    bundleMapOfTensor halfPlaneMetric (liouvilleT3 a₃)

theorem liouvilleVecFoulingMap_eq_liouvilleFoulingMap (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (a₁ a₃ : ℝ) :
    liouvilleVecFoulingMap A₀ B₀ a₁ a₃ =
      liouvilleFoulingMap (((2⁻¹ : ℝ) • coordU) * A₀) (((2⁻¹ : ℝ) • coordU) * B₀) a₁ a₃ := by
  rw [liouvilleVecFoulingMap, liouvilleFoulingMap_def]
  congr 2; ext α v
  rw [bundleMapOfTensor_ofVectorField, bundleMapOfTensor_ofVectorField,
    ← degreeOneEquiv_flatVectorField, ← degreeOneEquiv_flatVectorField,
    flatVectorField_halfPlane, flatVectorField_sharpOneForm]

/-- Coordinate formula for `liouvilleVecFoulingMap` (`(u / 2) A₀` and `(u / 2) B₀` in degree 0). -/
theorem liouvilleVecFoulingMap_apply (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) :
    let Ψ := liouvilleVecFoulingMap A₀ B₀ a₁ a₃
    let u := α.proj.1 0
    let v := α.proj.1 1
    (Ψ α).proj = α.proj ∧
      pu (Ψ α) = (u / 2) * A₀ α.proj + (a₁ / 2 + 6 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2) * pu α +
        (2 * a₃ * u * v) * pv α + (a₃ / u) * (pu α ^ 2 + pv α ^ 2) * pu α ∧
      pv (Ψ α) = (u / 2) * B₀ α.proj + (2 * a₃ * u * v) * pu α +
        (a₁ / 2 + 2 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2) * pv α +
        (a₃ / u) * (pu α ^ 2 + pv α ^ 2) * pv α := by
  rw [liouvilleVecFoulingMap_eq_liouvilleFoulingMap]
  rcases liouvilleFoulingMap_apply (((2⁻¹ : ℝ) • coordU) * A₀) (((2⁻¹ : ℝ) • coordU) * B₀)
    a₁ a₃ α with ⟨hp, h1, h2⟩
  refine ⟨hp, h1.trans ?_, h2.trans ?_⟩ <;> · simp [smul_eq_mul]; ring

/-- Characterization of `liouvilleVecFoulingMap` as a fouling map for `halfPlaneHamiltonian`
(`ReebCosy.tex`, lines 1571–1574 & 1585): iff `B₀ + u (∂_u B₀ - ∂_v A₀) = 0`. -/
theorem isFoulingMap_liouvilleVecFoulingMap_iff (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯)
    (a₁ a₃ : ℝ) :
    IsFoulingMap halfPlaneHamiltonian (liouvilleVecFoulingMap A₀ B₀ a₁ a₃) ↔
      ∀ p : halfPlaneOpen, B₀ p + p.1 0 * (partialU B₀ p - partialV A₀ p) = 0 := by
  rw [liouvilleVecFoulingMap, isFoulingMap_liouville_deg0_iff,
    foulingObstruction_halfPlaneVec_eq_zero_iff, funext_iff]
  refine forall_congr' fun p ↦ ?_
  simp only [Pi.sub_apply, Pi.zero_apply, partialU_mul_map, partialV_mul_map, partialU_smul_map,
    partialV_smul_map, partialU_coordU, partialV_coordU]
  simp only [ContMDiffMap.coe_smul, Pi.smul_apply, coordU_apply, smul_eq_mul]
  constructor <;> intro h <;> linarith

/-- Mechanical Hamiltonian `H_M(x, y, p_x, p_y)` on `T* M` for `g_M = (x + y)(dx² + dy²)` and
`V(x, y) = 3 x² + 2 x y + 3 y²` (`ReebCosy.tex`, lines 1541–1543). -/
def liouvilleHamiltonian :
    C^∞⟮I2cot, CotangentBundle I2 liouvilleOpen; ℝ⟯ :=
  mechanicalHamiltonian liouvilleMetric liouvillePotential

theorem dualMetric_liouvilleMetric_apply (q : liouvilleOpen)
    (α β : TangentSpace I2 q →L[ℝ] ℝ) :
    dualMetric liouvilleMetric q α β =
      (q.1 0 + q.1 1)⁻¹ * (α !₂[(1 : ℝ), 0] * β !₂[(1 : ℝ), 0] +
        α !₂[(0 : ℝ), 1] * β !₂[(0 : ℝ), 1]) := by
  let e₀ : TangentSpace I2 q := (!₂[(1 : ℝ), 0] : E2)
  let e₁ : TangentSpace I2 q := (!₂[(0 : ℝ), 1] : E2)
  let u : TangentSpace I2 q :=
    ((q.1 0 + q.1 1)⁻¹ * α e₀) • e₀ + ((q.1 0 + q.1 1)⁻¹ * α e₁) • e₁
  have hinv : (liouvilleMetric q).inverse α = u := by
    apply (liouvilleMetric.isInvertible q).injective
    rw [(liouvilleMetric.isInvertible q).self_apply_inverse]
    ext v
    have hq : q.1 0 + q.1 1 ≠ 0 := ((mem_liouvilleOpen_iff q.1).mp q.2).ne'
    have hv : v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i
      change v.ofLp i = v.ofLp 0 * e₀.ofLp i + v.ofLp 1 * e₁.ofLp i
      fin_cases i <;> simp [e₀, e₁]
    rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply,
      liouvilleMetric_apply, liouvilleMetric_apply]
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, e₀, e₁, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_mul, add_zero, zero_add]
    field_simp [hq]
  rw [dualMetric_def, hinv, map_add, map_smul, map_smul]
  simp only [smul_eq_mul, e₀, e₁]
  ring

theorem liouvilleHamiltonian_apply (α : CotangentBundle I2 liouvilleOpen) :
    liouvilleHamiltonian α =
      (α.2 !₂[(1 : ℝ), 0] ^ 2 + α.2 !₂[(0 : ℝ), 1] ^ 2) / (2 * (α.proj.1 0 + α.proj.1 1)) +
        3 * α.proj.1 0 ^ 2 + 2 * α.proj.1 0 * α.proj.1 1 + 3 * α.proj.1 1 ^ 2 := by
  have hq : α.proj.1 0 + α.proj.1 1 ≠ 0 := ((mem_liouvilleOpen_iff α.proj.1).mp α.proj.2).ne'
  rw [liouvilleHamiltonian, mechanicalHamiltonian_apply, dualMetric_liouvilleMetric_apply,
    liouvillePotential_apply]
  field_simp [hq]; ring

/-- The cotangent lift of `liouvilleDiffeomorph` pulls `halfPlaneHamiltonian` back to
`liouvilleHamiltonian` (`ReebCosy.tex`, lines 1543–1549). -/
theorem halfPlaneHamiltonian_comp_cotangent (α : CotangentBundle I2 liouvilleOpen) :
    halfPlaneHamiltonian (liouvilleDiffeomorph.cotangent α) = liouvilleHamiltonian α := by
  let β := liouvilleDiffeomorph.cotangent α
  have hproj : β.proj = liouvilleDiffeomorph α.proj := Diffeomorph.proj_cotangent _ _
  have hp0 : β.proj.1 0 = α.proj.1 0 + α.proj.1 1 := by
    rw [hproj, liouvilleDiffeomorph_apply, liouvilleCoordCLE_apply]; rfl
  have hp1 : β.proj.1 1 = α.proj.1 0 - α.proj.1 1 := by
    rw [hproj, liouvilleDiffeomorph_apply, liouvilleCoordCLE_apply]; rfl
  have hmf : ∀ w : TangentSpace I2 β.proj,
      β.2 w = α.2 (mfderiv I2 I2 liouvilleDiffeomorph.symm β.proj w) := fun w ↦ by
    rw [hproj]; exact Diffeomorph.cotangent_snd_apply liouvilleDiffeomorph α w
  have hu_vec : (mfderiv I2 I2 liouvilleDiffeomorph.symm β.proj (coordVecU β.proj) : E2) =
      (1 / 2 : ℝ) • !₂[(1 : ℝ), 0] + (1 / 2 : ℝ) • !₂[(0 : ℝ), 1] := by
    rw [mfderiv_liouvilleDiffeomorph_symm_apply, coordVecU_eq, liouvilleCoordCLE_symm_apply]
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i; fin_cases i <;> norm_num
  have hv_vec : (mfderiv I2 I2 liouvilleDiffeomorph.symm β.proj (coordVecV β.proj) : E2) =
      (1 / 2 : ℝ) • !₂[(1 : ℝ), 0] - (1 / 2 : ℝ) • !₂[(0 : ℝ), 1] := by
    rw [mfderiv_liouvilleDiffeomorph_symm_apply, coordVecV_eq, liouvilleCoordCLE_symm_apply]
    apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i; fin_cases i <;> norm_num
  have hpu : β.2 (coordVecU β.proj) =
      (1 / 2 : ℝ) * α.2 !₂[(1 : ℝ), 0] + (1 / 2 : ℝ) * α.2 !₂[(0 : ℝ), 1] := by
    let αE : E2 →L[ℝ] ℝ := α.2
    have h1 : β.2 (coordVecU β.proj) =
        αE (mfderiv I2 I2 liouvilleDiffeomorph.symm β.proj (coordVecU β.proj)) := hmf _
    rw [h1, hu_vec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
  have hpv : β.2 (coordVecV β.proj) =
      (1 / 2 : ℝ) * α.2 !₂[(1 : ℝ), 0] - (1 / 2 : ℝ) * α.2 !₂[(0 : ℝ), 1] := by
    let αE : E2 →L[ℝ] ℝ := α.2
    have h1 : β.2 (coordVecV β.proj) =
        αE (mfderiv I2 I2 liouvilleDiffeomorph.symm β.proj (coordVecV β.proj)) := hmf _
    rw [h1, hv_vec, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; rfl
  change halfPlaneHamiltonian β = liouvilleHamiltonian α
  rw [halfPlaneHamiltonian_apply, liouvilleHamiltonian_apply, hpu, hpv, hp0, hp1]
  have hq : α.proj.1 0 + α.proj.1 1 ≠ 0 := ((mem_liouvilleOpen_iff α.proj.1).mp α.proj.2).ne'
  field_simp [hq]; ring

theorem liouvilleHamiltonian_comp_cotangent_symm (β : CotangentBundle I2 halfPlaneOpen) :
    liouvilleHamiltonian (liouvilleDiffeomorph.cotangent.symm β) = halfPlaneHamiltonian β := by
  simpa [← Diffeomorph.cotangent_symm] using
    (halfPlaneHamiltonian_comp_cotangent (liouvilleDiffeomorph.cotangent.symm β)).symm

section DiffeomorphismTransport

variable {E H M F H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- Transport of a `BundleMapOverId J N` back to `T* M` along the cotangent lift of a smooth
diffeomorphism `h : M ≃ₘ⟮I, J⟯ N`, given by `(T*h)⁻¹ ∘ Ψ ∘ (T*h)`. -/
def pullbackBundleMapOverId (h : M ≃ₘ⟮I, J⟯ N) (Ψ : BundleMapOverId J N) :
    BundleMapOverId I M :=
  BundleMapOverId.ofMap (fun α ↦ h.cotangent.symm (Ψ (h.cotangent α)))
    ((isBundleMapOverId_iff _).mpr
      ⟨(h.cotangent.symm.contMDiff.comp Ψ.contMDiff).comp h.cotangent.contMDiff, fun α ↦ by
        rw [Diffeomorph.cotangent_symm, Diffeomorph.proj_cotangent, Ψ.proj_apply,
          Diffeomorph.proj_cotangent, h.symm_apply_apply]⟩)

@[simp] theorem pullbackBundleMapOverId_apply (h : M ≃ₘ⟮I, J⟯ N) (Ψ : BundleMapOverId J N)
    (α : CotangentBundle I M) :
    pullbackBundleMapOverId h Ψ α = h.cotangent.symm (Ψ (h.cotangent α)) :=
  BundleMapOverId.ofMap_apply _ _ α

theorem pulledBackSymplecticForm_pullbackBundleMapOverId (h : M ≃ₘ⟮I, J⟯ N)
    (Ψ : BundleMapOverId J N) :
    pulledBackSymplecticForm (pullbackBundleMapOverId h Ψ) =
      SmoothForm.mpullback h.cotangent h.cotangent.contMDiff (pulledBackSymplecticForm Ψ) := by
  rw [pulledBackSymplecticForm_def, pulledBackSymplecticForm_def]
  have hcomp : SmoothForm.mpullback (⇑(pullbackBundleMapOverId h Ψ))
        (pullbackBundleMapOverId h Ψ).contMDiff (CotangentBundle.symplecticForm I M) =
      SmoothForm.mpullback ((⇑h.symm.cotangent ∘ ⇑Ψ) ∘ ⇑h.cotangent)
        ((h.symm.cotangent.contMDiff.comp Ψ.contMDiff).comp h.cotangent.contMDiff)
        (CotangentBundle.symplecticForm I M) := by
    apply Subtype.ext; simp only [SmoothForm.coe_mpullback]; congr 1
    exact funext fun α ↦
      (pullbackBundleMapOverId_apply h Ψ α).trans (by rw [Diffeomorph.cotangent_symm]; rfl)
  rw [hcomp,
    ← SmoothForm.mpullback_mpullback h.cotangent (⇑h.symm.cotangent ∘ ⇑Ψ)
      h.cotangent.contMDiff (h.symm.cotangent.contMDiff.comp Ψ.contMDiff),
    ← SmoothForm.mpullback_mpullback Ψ h.symm.cotangent Ψ.contMDiff h.symm.cotangent.contMDiff,
    Diffeomorph.mpullback_cotangent_symplecticForm h.symm]

/-- Conjugation by the cotangent lift of a diffeomorphism `h : M ≃ₘ⟮I, J⟯ N` preserves the
fouling-map property between `(M, H_N ∘ T*h)` and `(N, H_N)`. -/
theorem isFoulingMap_pullbackBundleMapOverId_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (h : M ≃ₘ⟮I, J⟯ N) (Ψ : BundleMapOverId J N)
    {H_M : C^∞⟮I.prod 𝓘(ℝ, E →L[ℝ] ℝ), CotangentBundle I M; ℝ⟯}
    {H_N : C^∞⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), CotangentBundle J N; ℝ⟯}
    (hH : ∀ α : CotangentBundle I M, H_M α = H_N (h.cotangent α)) :
    IsFoulingMap H_M (pullbackBundleMapOverId h Ψ) ↔ IsFoulingMap H_N Ψ := by
  let φ := h.cotangent
  have hndM := (CotangentBundle.isSymplectic_symplecticForm (I := I) (M := M)).isNondegenerate
  have hndN := (CotangentBundle.isSymplectic_symplecticForm (I := J) (M := N)).isNondegenerate
  have hφσ : SmoothForm.mpullback φ φ.contMDiff (CotangentBundle.symplecticForm J N) =
      CotangentBundle.symplecticForm I M :=
    Diffeomorph.mpullback_cotangent_symplecticForm h
  have hsurj (α : CotangentBundle I M) :
      Function.Surjective (mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) φ α) :=
    (φ.isInvertible_mfderiv (n := ∞) (by simp) (x := α)).surjective
  have hX (α : CotangentBundle I M) :
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (J.prod 𝓘(ℝ, F →L[ℝ] ℝ)) φ α
          (hamiltonianSection H_M α) =
        hamiltonianSection H_N (φ α) := by
    have hH_eq : (H_M : CotangentBundle I M → ℝ) = H_N ∘ φ := funext hH
    rw [hamiltonianSection_apply, hamiltonianSection_apply, hH_eq]
    exact hndM.mfderiv_hamiltonianVectorField_comp hndN φ.contMDiff hφσ (hsurj α)
      (H_N.contMDiff.mdifferentiableAt (by simp))
  have hint :
      (pulledBackSymplecticForm (pullbackBundleMapOverId h Ψ)).interior (hamiltonianSection H_M) =
        SmoothForm.mpullback φ φ.contMDiff
          ((pulledBackSymplecticForm Ψ).interior (hamiltonianSection H_N)) := by
    apply Subtype.ext
    rw [SmoothForm.coe_interior, SmoothForm.coe_mpullback, SmoothForm.coe_interior,
      TauCeti.mpullback_interior φ (hamiltonianSection H_M) (hamiltonianSection H_N)
        (pulledBackSymplecticForm Ψ).1 hX,
      ← SmoothForm.coe_mpullback φ φ.contMDiff (pulledBackSymplecticForm Ψ),
      ← pulledBackSymplecticForm_pullbackBundleMapOverId h Ψ]
  rw [isFoulingMap_iff_mextDeriv_interior_eq_zero, isFoulingMap_iff_mextDeriv_interior_eq_zero,
    hint, SmoothForm.mextDerivₗ_mpullback]
  constructor
  · intro h0
    have h1 := congrArg (SmoothForm.mpullback φ.symm φ.symm.contMDiff) h0
    rwa [SmoothForm.mpullback_symm_mpullback, map_zero] at h1
  · intro h0
    rw [h0, map_zero]

end DiffeomorphismTransport

/-- Section 7 polynomial bundle map transported to `T* liouvilleOpen` along
`liouvilleDiffeomorph`. -/
def liouvilleOpenFoulingMap (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) :
    BundleMapOverId I2 liouvilleOpen :=
  pullbackBundleMapOverId liouvilleDiffeomorph (liouvilleFoulingMap A₀ B₀ a₁ a₃)

theorem isFoulingMap_liouvilleOpenFoulingMap_iff
    (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) :
    IsFoulingMap liouvilleHamiltonian (liouvilleOpenFoulingMap A₀ B₀ a₁ a₃) ↔
      partialU B₀ - partialV A₀ = 0 :=
  (isFoulingMap_pullbackBundleMapOverId_iff liouvilleDiffeomorph (liouvilleFoulingMap A₀ B₀ a₁ a₃)
    (fun α ↦ (halfPlaneHamiltonian_comp_cotangent α).symm)).trans
    (isFoulingMap_liouvilleFoulingMap_iff A₀ B₀ a₁ a₃)

end LiouvilleFoulingMapAndCorrespondence

/-! ### Trace first integrals `f₁, f₂` and functional independence (`ReebCosy.tex`, L1587–1620) -/

section TraceFirstIntegralsAndIndependence

private def cotangentFiberCLE_HP : (E2 →L[ℝ] ℝ) ≃L[ℝ] ℝ × ℝ where
  toFun ξ := (ξ !₂[(1 : ℝ), 0], ξ !₂[(0 : ℝ), 1])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := v.1 • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) +
    v.2 • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)
  left_inv ξ := ContinuousLinearMap.ext fun x ↦ by
    have hx : x = x.ofLp 0 • !₂[(1 : ℝ), 0] + x.ofLp 1 • !₂[(0 : ℝ), 1] := by
      apply (WithLp.equiv 2 (Fin 2 → ℝ)).injective; ext i; fin_cases i <;> simp
    conv_rhs => rw [hx, map_add, map_smul, map_smul]
    simp only [add_apply, smul_apply, PiLp.proj_apply, smul_eq_mul]
    ring
  right_inv v := by ext <;> simp
  continuous_toFun :=
    (ContinuousLinearMap.apply ℝ ℝ (!₂[(1 : ℝ), 0] : E2)).continuous.prodMk
      (ContinuousLinearMap.apply ℝ ℝ (!₂[(0 : ℝ), 1] : E2)).continuous
  continuous_invFun :=
    (continuous_fst.smul continuous_const).add (continuous_snd.smul continuous_const)

private theorem cotangentFiberCLE_HP_apply (ξ : E2 →L[ℝ] ℝ) :
    cotangentFiberCLE_HP ξ = (ξ !₂[(1 : ℝ), 0], ξ !₂[(0 : ℝ), 1]) := rfl

private theorem cotangentFiberCLE_HP_symm_apply (v : ℝ × ℝ) :
    cotangentFiberCLE_HP.symm v =
      v.1 • (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) +
        v.2 • (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) := rfl

private def cotangentFiberEquivHP : (E2 →L[ℝ] ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
  cotangentFiberCLE_HP.toLinearEquiv.trans
    { toFun := fun v ↦ ![v.1, v.2]
      map_add' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      map_smul' := fun _ _ ↦ funext fun i ↦ by fin_cases i <;> rfl
      invFun := fun w ↦ (w 0, w 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun w ↦ funext fun i ↦ by fin_cases i <;> rfl }

private theorem cotangentFiberEquivHP_symm_basis (j : Fin 2) :
    cotangentFiberEquivHP.symm (Pi.basisFun ℝ (Fin 2) j) =
      if j = 0 then (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)
      else (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) := by
  fin_cases j <;> apply ContinuousLinearMap.ext <;> intro x <;>
    simp [cotangentFiberEquivHP, cotangentFiberCLE_HP_symm_apply]

private def cotangentSpaceEquivE2 (q : halfPlaneOpen) :
    (TangentSpace I2 q →L[ℝ] ℝ) ≃ₗ[ℝ] (E2 →L[ℝ] ℝ) :=
  { toFun := id, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }

private abbrev mkHP (q : halfPlaneOpen) (p : E2 →L[ℝ] ℝ) :
    CotangentBundle I2 halfPlaneOpen :=
  TotalSpace.mk' (E2 →L[ℝ] ℝ) (E := fun y : halfPlaneOpen ↦ TangentSpace I2 y →L[ℝ] ℝ) q p

private theorem verticalFiberDeriv_HP_matrix (Ψ : BundleMapOverId I2 halfPlaneOpen)
    (α : CotangentBundle I2 halfPlaneOpen) {g₀ g₁ : ℝ × ℝ → ℝ} {m00 m01 m10 m11 : ℝ}
    (hpu : ∀ p : E2 →L[ℝ] ℝ, pu (Ψ (mkHP α.proj p)) = g₀ (p !₂[1, 0], p !₂[0, 1]))
    (hpv : ∀ p : E2 →L[ℝ] ℝ, pv (Ψ (mkHP α.proj p)) = g₁ (p !₂[1, 0], p !₂[0, 1]))
    (hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pu α, pv α))
    (hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pu α, pv α)) :
    LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
        (((cotangentSpaceEquivE2 α.proj).trans cotangentFiberEquivHP).conj
          (verticalFiberDeriv Ψ α).toLinearMap) =
      !![m00, m01; m10, m11] := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let L_clm : (E2 →L[ℝ] ℝ) →L[ℝ] (E2 →L[ℝ] ℝ) :=
    cotangentFiberCLE_HP.symm.toContinuousLinearMap.comp
      (L.comp cotangentFiberCLE_HP.toContinuousLinearMap)
  let p₀ : E2 →L[ℝ] ℝ := α.2
  have hpt : cotangentFiberCLE_HP p₀ = (pu α, pv α) := by
    rw [cotangentFiberCLE_HP_apply, pu_apply, pv_apply]
    ext
    · exact congrArg (fun v : E2 ↦ p₀ v) (coordVecU_eq α.proj).symm
    · exact congrArg (fun v : E2 ↦ p₀ v) (coordVecV_eq α.proj).symm
  have hG : HasFDerivAt (fun p : E2 →L[ℝ] ℝ ↦ cotangentFiberCLE_HP.symm
      (g₀ (cotangentFiberCLE_HP p), g₁ (cotangentFiberCLE_HP p))) L_clm p₀ := by
    rw [← hpt] at hg₀ hg₁
    exact cotangentFiberCLE_HP.symm.hasFDerivAt.comp p₀
      ((hg₀.prodMk hg₁).comp p₀ cotangentFiberCLE_HP.hasFDerivAt)
  have heq : ∀ p : E2 →L[ℝ] ℝ, (Ψ.fiberMap (mkHP α.proj p) : E2 →L[ℝ] ℝ) =
      cotangentFiberCLE_HP.symm
        (g₀ (cotangentFiberCLE_HP p), g₁ (cotangentFiberCLE_HP p)) := by
    intro p
    apply cotangentFiberCLE_HP.injective
    rw [cotangentFiberCLE_HP.apply_symm_apply]
    ext
    · rw [cotangentFiberCLE_HP_apply, ← hpu p, pu_bundleMapOverId_apply]
      exact congrArg (fun v : E2 ↦ (Ψ.fiberMap (mkHP α.proj p) : E2 →L[ℝ] ℝ) v)
        (coordVecU_eq α.proj).symm
    · rw [cotangentFiberCLE_HP_apply, ← hpv p, pv_bundleMapOverId_apply]
      exact congrArg (fun v : E2 ↦ (Ψ.fiberMap (mkHP α.proj p) : E2 →L[ℝ] ℝ) v)
        (coordVecV_eq α.proj).symm
  have hG_psi : HasFDerivAt (fun p : E2 →L[ℝ] ℝ ↦
      (Ψ.fiberMap (mkHP α.proj p) : E2 →L[ℝ] ℝ)) L_clm p₀ :=
    hG.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)
  have hvfd (δp : TangentSpace I2 α.proj →L[ℝ] ℝ) :
      (verticalFiberDeriv Ψ α δp : E2 →L[ℝ] ℝ) = L_clm (δp : E2 →L[ℝ] ℝ) := by
    rw [verticalFiberDeriv_apply]
    exact congrArg (· (δp : E2 →L[ℝ] ℝ)) hG_psi.fderiv
  ext i j
  rw [LinearMap.toMatrix_apply]
  change (cotangentFiberEquivHP (verticalFiberDeriv Ψ α ((cotangentSpaceEquivE2 α.proj).symm
    (cotangentFiberEquivHP.symm (Pi.basisFun ℝ (Fin 2) j))) : E2 →L[ℝ] ℝ)) i = _
  rw [hvfd, show (((cotangentSpaceEquivE2 α.proj).symm
    (cotangentFiberEquivHP.symm (Pi.basisFun ℝ (Fin 2) j)) : TangentSpace I2 α.proj →L[ℝ] ℝ) :
      E2 →L[ℝ] ℝ) = cotangentFiberEquivHP.symm (Pi.basisFun ℝ (Fin 2) j) from rfl,
    cotangentFiberEquivHP_symm_basis]
  fin_cases i <;> fin_cases j <;>
    simp [L_clm, L, cotangentFiberEquivHP, cotangentFiberCLE_HP_apply,
      cotangentFiberCLE_HP_symm_apply, PiLp.proj_apply]

private theorem cotangentEndPow_one_eq {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {JM : ModelWithCorners ℝ EM HM}
    [TopologicalSpace M] [ChartedSpace HM M] [IsManifold JM ∞ M]
    (T : CotangentEndField JM M) :
    cotangentEndPow T 1 = T :=
  CotangentEndField.ext (funext fun y ↦ cotangentEndPow_one_apply T y)

private theorem trace_foulingOperator_HP_of_hasFDerivAt
    (Ψ : BundleMapOverId I2 halfPlaneOpen) (α : CotangentBundle I2 halfPlaneOpen)
    {g₀ g₁ : ℝ × ℝ → ℝ} {m00 m01 m10 m11 : ℝ}
    (hpu : ∀ p : E2 →L[ℝ] ℝ, pu (Ψ (mkHP α.proj p)) = g₀ (p !₂[1, 0], p !₂[0, 1]))
    (hpv : ∀ p : E2 →L[ℝ] ℝ, pv (Ψ (mkHP α.proj p)) = g₁ (p !₂[1, 0], p !₂[0, 1]))
    (hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pu α, pv α))
    (hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pu α, pv α)) :
    traceCotangentEnd (foulingOperator Ψ) α = 2 * (m00 + m11) := by
  have h1 := trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ 1 α
  rw [cotangentEndPow_one_eq] at h1
  have htr : traceCotangentEnd (foulingOperator Ψ) α =
      2 * LinearMap.trace ℝ (TangentSpace I2 α.proj →L[ℝ] ℝ)
        (verticalFiberDeriv Ψ α).toLinearMap := by
    simpa [pow_one] using h1
  let e := (cotangentSpaceEquivE2 α.proj).trans cotangentFiberEquivHP
  rw [htr, ← LinearMap.trace_conj' _ e, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2)),
    verticalFiberDeriv_HP_matrix Ψ α hpu hpv hg₀ hg₁, Matrix.trace_fin_two]
  rfl

private theorem trace_foulingOperator_sq_HP_of_hasFDerivAt
    (Ψ : BundleMapOverId I2 halfPlaneOpen) (α : CotangentBundle I2 halfPlaneOpen)
    {g₀ g₁ : ℝ × ℝ → ℝ} {m00 m01 m10 m11 : ℝ}
    (hpu : ∀ p : E2 →L[ℝ] ℝ, pu (Ψ (mkHP α.proj p)) = g₀ (p !₂[1, 0], p !₂[0, 1]))
    (hpv : ∀ p : E2 →L[ℝ] ℝ, pv (Ψ (mkHP α.proj p)) = g₁ (p !₂[1, 0], p !₂[0, 1]))
    (hg₀ : HasFDerivAt g₀
      (m00 • ContinuousLinearMap.fst ℝ ℝ ℝ + m01 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pu α, pv α))
    (hg₁ : HasFDerivAt g₁
      (m10 • ContinuousLinearMap.fst ℝ ℝ ℝ + m11 • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (pu α, pv α)) :
    traceCotangentEnd (cotangentEndPow (foulingOperator Ψ) 2) α =
      2 * (m00 ^ 2 + 2 * m01 * m10 + m11 ^ 2) := by
  let e := (cotangentSpaceEquivE2 α.proj).trans cotangentFiberEquivHP
  rw [trace_foulingOperator_pow_eq_two_mul_trace_fderiv_pow Ψ 2 α,
    ← LinearMap.trace_conj' _ e, LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2))]
  have hconj : e.conj ((verticalFiberDeriv Ψ α).toLinearMap ^ 2) =
      (e.conj (verticalFiberDeriv Ψ α).toLinearMap) ^ 2 := by
    rw [pow_two, pow_two]
    apply LinearMap.ext; intro x
    simp [LinearEquiv.conj_apply]
  rw [hconj, ← LinearMap.toMatrix_pow,
    verticalFiberDeriv_HP_matrix Ψ α hpu hpv hg₀ hg₁, Matrix.trace_fin_two,
    sq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  ring

private theorem liouvilleFouling_fiber_hasFDerivAt
    (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ) (α : CotangentBundle I2 halfPlaneOpen) :
    let u := α.proj.1 0
    let v := α.proj.1 1
    let p_u := pu α
    let p_v := pv α
    let c₁ := a₁ / 2 + 6 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2
    let c₂ := 2 * a₃ * u * v
    let c₃ := a₁ / 2 + 2 * a₃ * u ^ 2 + 2 * a₃ * v ^ 2
    let k := a₃ / u
    let g₀ : ℝ × ℝ → ℝ := fun q ↦
      A₀ α.proj + c₁ * q.1 + c₂ * q.2 + k * (q.1 ^ 2 + q.2 ^ 2) * q.1
    let g₁ : ℝ × ℝ → ℝ := fun q ↦
      B₀ α.proj + c₂ * q.1 + c₃ * q.2 + k * (q.1 ^ 2 + q.2 ^ 2) * q.2
    let J₀₀ := c₁ + k * (3 * p_u ^ 2 + p_v ^ 2)
    let J₀₁ := c₂ + k * (2 * p_u * p_v)
    let J₁₁ := c₃ + k * (p_u ^ 2 + 3 * p_v ^ 2)
    (∀ p : E2 →L[ℝ] ℝ, pu (liouvilleFoulingMap A₀ B₀ a₁ a₃ (mkHP α.proj p)) =
      g₀ (p !₂[1, 0], p !₂[0, 1])) ∧
    (∀ p : E2 →L[ℝ] ℝ, pv (liouvilleFoulingMap A₀ B₀ a₁ a₃ (mkHP α.proj p)) =
      g₁ (p !₂[1, 0], p !₂[0, 1])) ∧
    HasFDerivAt g₀
      (J₀₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + J₀₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p_u, p_v) ∧
    HasFDerivAt g₁
      (J₀₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + J₁₁ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (p_u, p_v) := by
  intro u v p_u p_v c₁ c₂ c₃ k g₀ g₁ J₀₀ J₀₁ J₁₁
  have hpu : ∀ p : E2 →L[ℝ] ℝ,
      pu (liouvilleFoulingMap A₀ B₀ a₁ a₃ (mkHP α.proj p)) =
        g₀ (p !₂[1, 0], p !₂[0, 1]) := fun p ↦
    (liouvilleFoulingMap_apply A₀ B₀ a₁ a₃ (mkHP α.proj p)).2.1.trans (by
      simp [g₀, pu_apply, pv_apply, coordVecU_eq, coordVecV_eq, c₁, c₂, k, u, v]; rfl)
  have hpv : ∀ p : E2 →L[ℝ] ℝ,
      pv (liouvilleFoulingMap A₀ B₀ a₁ a₃ (mkHP α.proj p)) =
        g₁ (p !₂[1, 0], p !₂[0, 1]) := fun p ↦
    (liouvilleFoulingMap_apply A₀ B₀ a₁ a₃ (mkHP α.proj p)).2.2.trans (by
      simp [g₁, pu_apply, pv_apply, coordVecU_eq, coordVecV_eq, c₂, c₃, k, u, v]; rfl)
  let F := ContinuousLinearMap.fst ℝ ℝ ℝ; let S := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hF : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1) F (p_u, p_v) := F.hasFDerivAt
  have hS : HasFDerivAt (fun q : ℝ × ℝ ↦ q.2) S (p_u, p_v) := S.hasFDerivAt
  have hsq : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
      ((2 * p_u) • F + (2 * p_v) • S) (p_u, p_v) :=
    ((hF.pow 2).add (hS.pow 2)).congr_fderiv (by
      apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul, F, S]; ring)
  have hg₀ : HasFDerivAt g₀ (J₀₀ • F + J₀₁ • S) (p_u, p_v) :=
    ((((hasFDerivAt_const (A₀ α.proj) (p_u, p_v)).add (hF.const_mul c₁)).add (hS.const_mul c₂)).add
      ((hsq.const_mul k).mul hF)).congr_fderiv (by
        apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
        simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, F, S, J₀₀, J₀₁, c₁, c₂, k]; ring)
  have hg₁ : HasFDerivAt g₁ (J₀₁ • F + J₁₁ • S) (p_u, p_v) :=
    ((((hasFDerivAt_const (B₀ α.proj) (p_u, p_v)).add (hF.const_mul c₂)).add (hS.const_mul c₃)).add
      ((hsq.const_mul k).mul hS)).congr_fderiv (by
        apply ContinuousLinearMap.ext; rintro ⟨x, y⟩
        simp only [add_apply, zero_apply, smul_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', smul_eq_mul, F, S, J₀₁, J₁₁, c₂, c₃, k]; ring)
  exact ⟨hpu, hpv, hg₀, hg₁⟩

/-- Exact value of the degree-1 trace `\mathrm{Tr}(L_{Ψ_T})` on `T* M'`: equals
`2 a₁ + 8 a₃ H` (twice the paper's `f₁` at `ReebCosy.tex`, lines 1589–1593). -/
theorem trace_liouvilleFoulingMap_one (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) :
    traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) α =
      2 * a₁ + 8 * a₃ * halfPlaneHamiltonian α := by
  rcases liouvilleFouling_fiber_hasFDerivAt A₀ B₀ a₁ a₃ α with ⟨hpu, hpv, hg₀, hg₁⟩
  rw [trace_foulingOperator_HP_of_hasFDerivAt _ α hpu hpv hg₀ hg₁,
    halfPlaneHamiltonian_apply, ← pu_apply, ← pv_apply]
  have hu : α.proj.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2).ne'
  field_simp [hu]; ring

/-- Exact value of the degree-2 trace `\mathrm{Tr}(L_{Ψ_T}^2)` on `T* M'`: equals twice the
paper's `f₂` (`ReebCosy.tex`, lines 1596–1619). -/
theorem trace_liouvilleFoulingMap_two (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) :
    traceCotangentEnd (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2) α =
      (a₁ + 4 * a₃ * halfPlaneHamiltonian α) ^ 2 +
        (4 * a₃ ^ 2 / α.proj.1 0 ^ 2) *
          ((pu α ^ 2 - pv α ^ 2 + 2 * α.proj.1 0 ^ 3) ^ 2 +
            (2 * pu α * pv α + 2 * α.proj.1 0 ^ 2 * α.proj.1 1) ^ 2) := by
  rcases liouvilleFouling_fiber_hasFDerivAt A₀ B₀ a₁ a₃ α with ⟨hpu, hpv, hg₀, hg₁⟩
  rw [trace_foulingOperator_sq_HP_of_hasFDerivAt _ α hpu hpv hg₀ hg₁,
    halfPlaneHamiltonian_apply, ← pu_apply, ← pv_apply]
  have hu : α.proj.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2).ne'
  field_simp [hu]; ring

/-- Algebraic equivalence between the expanded and factored forms of `f₂` in `ReebCosy.tex`
(lines 1597–1609 vs. lines 1610–1617). -/
theorem liouville_f2_expanded_eq_factored (a₁ a₃ : ℝ) (α : CotangentBundle I2 halfPlaneOpen) :
    let u := α.proj.1 0
    let v := α.proj.1 1
    let p_u := pu α
    let p_v := pv α
    (a₁ ^ 2 / 2 + 4 * a₁ * a₃ / u * (p_u ^ 2 + p_v ^ 2) + 8 * a₁ * a₃ * u ^ 2 +
        4 * a₁ * a₃ * v ^ 2 + 10 * a₃ ^ 2 / u ^ 2 * (p_u ^ 2 + p_v ^ 2) ^ 2 +
        40 * a₃ ^ 2 * u * p_u ^ 2 + 24 * a₃ ^ 2 * u * p_v ^ 2 +
        16 * a₃ ^ 2 * v ^ 2 / u * (p_u ^ 2 + p_v ^ 2) + 16 * a₃ ^ 2 * v * p_u * p_v +
        40 * a₃ ^ 2 * u ^ 4 + 40 * a₃ ^ 2 * u ^ 2 * v ^ 2 + 8 * a₃ ^ 2 * v ^ 4) =
      (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian α) ^ 2 +
        (2 * a₃ ^ 2 / u ^ 2) * ((p_u ^ 2 - p_v ^ 2 + 2 * u ^ 3) ^ 2 +
          (2 * p_u * p_v + 2 * u ^ 2 * v) ^ 2) := by
  have hu : α.proj.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2).ne'
  dsimp only
  rw [halfPlaneHamiltonian_apply, ← pu_apply, ← pv_apply]
  field_simp [hu]; ring

theorem isFirstIntegral_trace_liouvilleFoulingMap_one
    {A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯} (a₁ a₃ : ℝ)
    (h0 : partialU B₀ - partialV A₀ = 0) (α : CotangentBundle I2 halfPlaneOpen) :
    mvfderiv I2cot
      (traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃))) α
      (hamiltonianSection halfPlaneHamiltonian α) = 0 := by
  have hΨ := (isFoulingMap_liouvilleFoulingMap_iff A₀ B₀ a₁ a₃).mpr h0
  simpa only [cotangentEndPow_one_eq] using isFirstIntegral_trace_foulingOperator_pow hΨ 1 α

theorem poissonBracket_trace_liouvilleFoulingMap_one
    {A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯} (a₁ a₃ : ℝ)
    (h0 : partialU B₀ - partialV A₀ = 0) :
    (CotangentBundle.symplecticForm I2 halfPlaneOpen).poissonBracket
      (traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)))
      halfPlaneHamiltonian = 0 := by
  have hΨ := (isFoulingMap_liouvilleFoulingMap_iff A₀ B₀ a₁ a₃).mpr h0
  simpa only [cotangentEndPow_one_eq] using poissonBracket_trace_foulingOperator_pow_eq_zero hΨ 1

theorem isFirstIntegral_trace_liouvilleFoulingMap_two
    {A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯} (a₁ a₃ : ℝ)
    (h0 : partialU B₀ - partialV A₀ = 0) (α : CotangentBundle I2 halfPlaneOpen) :
    mvfderiv I2cot
      (traceCotangentEnd (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2))
      α (hamiltonianSection halfPlaneHamiltonian α) = 0 :=
  isFirstIntegral_trace_foulingOperator_pow
    ((isFoulingMap_liouvilleFoulingMap_iff A₀ B₀ a₁ a₃).mpr h0) 2 α

theorem poissonBracket_trace_liouvilleFoulingMap_two
    {A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯} (a₁ a₃ : ℝ)
    (h0 : partialU B₀ - partialV A₀ = 0) :
    (CotangentBundle.symplecticForm I2 halfPlaneOpen).poissonBracket
      (traceCotangentEnd (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2))
      halfPlaneHamiltonian = 0 :=
  poissonBracket_trace_foulingOperator_pow_eq_zero
    ((isFoulingMap_liouvilleFoulingMap_iff A₀ B₀ a₁ a₃).mpr h0) 2

private theorem partialU_zero_sub_partialV_zero :
    partialU (0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯) -
      partialV (0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯) = 0 := by
  ext p; simp only [Pi.sub_apply, partialU_zero_map, partialV_zero_map, sub_zero, Pi.zero_apply]

private theorem liouville_f1_eq (a₁ a₃ : ℝ) :
    (fun β : CotangentBundle I2 halfPlaneOpen ↦ a₁ + 4 * a₃ * halfPlaneHamiltonian β) =
      (2⁻¹ : ℝ) • traceCotangentEnd (foulingOperator (liouvilleFoulingMap 0 0 a₁ a₃)) := by
  ext β; rw [Pi.smul_apply, trace_liouvilleFoulingMap_one, smul_eq_mul]; ring

private theorem liouville_f2_eq (a₁ a₃ : ℝ) :
    (fun β : CotangentBundle I2 halfPlaneOpen ↦
      (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2 +
        (2 * a₃ ^ 2 / β.proj.1 0 ^ 2) *
          ((pu β ^ 2 - pv β ^ 2 + 2 * β.proj.1 0 ^ 3) ^ 2 +
            (2 * pu β * pv β + 2 * β.proj.1 0 ^ 2 * β.proj.1 1) ^ 2)) =
      (2⁻¹ : ℝ) • traceCotangentEnd
        (cotangentEndPow (foulingOperator (liouvilleFoulingMap 0 0 a₁ a₃)) 2) := by
  ext β; rw [Pi.smul_apply, trace_liouvilleFoulingMap_two, smul_eq_mul]; ring

theorem isFirstIntegral_liouville_f1 (a₁ a₃ : ℝ) (α : CotangentBundle I2 halfPlaneOpen) :
    mvfderiv I2cot (fun β ↦ a₁ + 4 * a₃ * halfPlaneHamiltonian β) α
      (hamiltonianSection halfPlaneHamiltonian α) = 0 := by
  rw [liouville_f1_eq, mvfderiv_const_smul_field, smul_apply,
    isFirstIntegral_trace_liouvilleFoulingMap_one a₁ a₃ partialU_zero_sub_partialV_zero, smul_zero]

theorem isFirstIntegral_liouville_f2 (a₁ a₃ : ℝ) (α : CotangentBundle I2 halfPlaneOpen) :
    mvfderiv I2cot
      (fun β ↦ (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2 +
        (2 * a₃ ^ 2 / β.proj.1 0 ^ 2) *
          ((pu β ^ 2 - pv β ^ 2 + 2 * β.proj.1 0 ^ 3) ^ 2 +
            (2 * pu β * pv β + 2 * β.proj.1 0 ^ 2 * β.proj.1 1) ^ 2))
      α (hamiltonianSection halfPlaneHamiltonian α) = 0 := by
  rw [liouville_f2_eq, mvfderiv_const_smul_field, smul_apply,
    isFirstIntegral_trace_liouvilleFoulingMap_two a₁ a₃ partialU_zero_sub_partialV_zero, smul_zero]

/-- Dense open locus in `T* M'` where `(f₁, f₂)` are functionally independent:
`v (p_u² - p_v²) - 2 u p_u p_v ≠ 0`. -/
def liouvilleIndepOpenSet : Set (CotangentBundle I2 halfPlaneOpen) :=
  {α | α.proj.1 1 * (pu α ^ 2 - pv α ^ 2) - 2 * α.proj.1 0 * pu α * pv α ≠ 0}

@[simp] theorem mem_liouvilleIndepOpenSet_iff (α : CotangentBundle I2 halfPlaneOpen) :
    α ∈ liouvilleIndepOpenSet ↔
      α.proj.1 1 * (pu α ^ 2 - pv α ^ 2) - 2 * α.proj.1 0 * pu α * pv α ≠ 0 := by rfl

theorem nonempty_liouvilleIndepOpenSet : liouvilleIndepOpenSet.Nonempty := by
  refine ⟨mkHP (halfPlanePt 1 1 one_pos) (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ), ?_⟩
  rw [mem_liouvilleIndepOpenSet_iff, pu_apply, pv_apply]
  change (halfPlanePt 1 1 one_pos).1 1 *
      ((EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) (coordVecU (halfPlanePt 1 1 one_pos)) ^ 2 -
        (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) (coordVecV (halfPlanePt 1 1 one_pos)) ^ 2) -
    2 * (halfPlanePt 1 1 one_pos).1 0 *
      (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) (coordVecU (halfPlanePt 1 1 one_pos)) *
      (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) (coordVecV (halfPlanePt 1 1 one_pos)) ≠ 0
  have hpu : (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) (coordVecU (halfPlanePt 1 1 one_pos)) = 1 := by
    change (coordVecU (halfPlanePt 1 1 one_pos)).ofLp 0 = 1; simp
  have hpv : (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) (coordVecV (halfPlanePt 1 1 one_pos)) = 0 := by
    change (coordVecV (halfPlanePt 1 1 one_pos)).ofLp 0 = 0; simp
  rw [hpu, hpv, halfPlanePt_zero, halfPlanePt_one]; norm_num

theorem isOpen_liouvilleIndepOpenSet : IsOpen liouvilleIndepOpenSet := by
  have hproj : Continuous (fun α : CotangentBundle I2 halfPlaneOpen ↦ α.proj) :=
    FiberBundle.continuous_proj (E2 →L[ℝ] ℝ) (fun q : halfPlaneOpen ↦ TangentSpace I2 q →L[ℝ] ℝ)
  have hu : Continuous (fun α : CotangentBundle I2 halfPlaneOpen ↦ α.proj.1 0) :=
    (EuclideanSpace.proj 0).continuous.comp (continuous_subtype_val.comp hproj)
  have hv : Continuous (fun α : CotangentBundle I2 halfPlaneOpen ↦ α.proj.1 1) :=
    (EuclideanSpace.proj 1).continuous.comp (continuous_subtype_val.comp hproj)
  have hcont : Continuous (fun α : CotangentBundle I2 halfPlaneOpen ↦
      α.proj.1 1 * (pu α ^ 2 - pv α ^ 2) - 2 * α.proj.1 0 * pu α * pv α) :=
    (hv.mul ((pu.contMDiff.continuous.pow 2).sub (pv.contMDiff.continuous.pow 2))).sub
      (((continuous_const.mul hu).mul pu.contMDiff.continuous).mul pv.contMDiff.continuous)
  exact isOpen_ne_fun hcont continuous_const

theorem dense_liouvilleIndepOpenSet : Dense liouvilleIndepOpenSet := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨α, hαU⟩ := hUne
  let u := α.proj.1 0
  let v := α.proj.1 1
  have hu_pos : 0 < u := (mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2
  let δ : E2 →L[ℝ] ℝ :=
    if v = 0 then (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) + (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)
    else (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)
  let p₀ : E2 →L[ℝ] ℝ := α.2
  let γ : ℝ → CotangentBundle I2 halfPlaneOpen := fun t ↦ mkHP α.proj (p₀ + t • δ)
  have hγ_d : ∀ t : ℝ, HasMFDerivAt 𝓘(ℝ, ℝ) I2cot γ t
      ((ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ δ)) := fun t ↦ by
    have hadd : (fun s : ℝ ↦ p₀ + s • δ) = fun s : ℝ ↦ (s • δ) + p₀ :=
      funext fun _ ↦ add_comm _ _
    have hder : HasDerivAt (fun s : ℝ ↦ s • δ + p₀) ((1 : ℝ) • δ) t :=
      ((hasDerivAt_id' t).smul_const δ).add_const p₀
    rw [one_smul] at hder
    exact CotangentBundle.hasMFDerivAt_mk α.proj
      (hasMFDerivAt_iff_hasFDerivAt.mpr (hadd ▸ hder.hasFDerivAt))
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (hγ_d t).continuousAt
  have hγ0 : γ 0 = α := by
    cases α; exact congrArg (TotalSpace.mk' _ _) (by rw [zero_smul, add_zero])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU.preimage hγ_cont) 0 (by simpa [hγ0] using hαU)
  let t : ℝ := ε / 4
  have ht_pos : 0 < t := by dsimp only [t]; positivity
  have ht1 : γ t ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht_pos.le]; dsimp only [t]; linarith)
  have ht2 : γ (2 * t) ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
    dsimp only [t]; linarith)
  have ht3 : γ (3 * t) ∈ U := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by linarith)]
    dsimp only [t]; linarith)
  let Q : ℝ → ℝ := fun s ↦
    (γ s).proj.1 1 * (pu (γ s) ^ 2 - pv (γ s) ^ 2) - 2 * (γ s).proj.1 0 * pu (γ s) * pv (γ s)
  let uVec : E2 := coordVecU α.proj
  let vVec : E2 := coordVecV α.proj
  have hp₀_u : p₀ uVec = pu α := (pu_apply α).symm
  have hp₀_v : p₀ vVec = pv α := (pv_apply α).symm
  have hU0 : (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) uVec = 1 := by
    change uVec.ofLp 0 = 1; exact coordVecU_ofLp_zero α.proj
  have hV0 : (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ) vVec = 0 := by
    change vVec.ofLp 0 = 0; exact coordVecV_ofLp_zero α.proj
  have hU1 : (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) uVec = 0 := by
    change uVec.ofLp 1 = 0; exact coordVecU_ofLp_one α.proj
  have hV1 : (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ) vVec = 1 := by
    change vVec.ofLp 1 = 1; exact coordVecV_ofLp_one α.proj
  have hQ_base (s : ℝ) : Q s =
      v * ((pu α + s * δ uVec) ^ 2 - (pv α + s * δ vVec) ^ 2) -
        2 * u * (pu α + s * δ uVec) * (pv α + s * δ vVec) := by
    have hpu_s : pu (mkHP α.proj (p₀ + s • δ)) = pu α + s * δ uVec := by
      rw [pu_apply]; change (p₀ + s • δ) uVec = _
      rw [add_apply, smul_apply, smul_eq_mul, hp₀_u]
    have hpv_s : pv (mkHP α.proj (p₀ + s • δ)) = pv α + s * δ vVec := by
      rw [pv_apply]; change (p₀ + s • δ) vVec = _
      rw [add_apply, smul_apply, smul_eq_mul, hp₀_v]
    dsimp only [Q, γ]; rw [hpu_s, hpv_s]
  have hcomb : Q t - 2 * Q (2 * t) + Q (3 * t) ≠ 0 := by
    rw [hQ_base t, hQ_base (2 * t), hQ_base (3 * t)]
    by_cases hv : v = 0
    · have hdU : δ uVec = 1 := by simp [δ, hv, hU0, hU1]
      have hdV : δ vVec = 1 := by simp [δ, hv, hV0, hV1]
      rw [hv, hdU, hdV]
      have hlin : (0 * ((pu α + t * 1) ^ 2 - (pv α + t * 1) ^ 2) -
          2 * u * (pu α + t * 1) * (pv α + t * 1)) -
          2 * (0 * ((pu α + 2 * t * 1) ^ 2 - (pv α + 2 * t * 1) ^ 2) -
            2 * u * (pu α + 2 * t * 1) * (pv α + 2 * t * 1)) +
          (0 * ((pu α + 3 * t * 1) ^ 2 - (pv α + 3 * t * 1) ^ 2) -
            2 * u * (pu α + 3 * t * 1) * (pv α + 3 * t * 1)) = -(4 * u * t ^ 2) := by ring
      rw [hlin, neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hu_pos.ne') (pow_ne_zero 2 ht_pos.ne')
    · have hdU : δ uVec = 1 := by simp [δ, hv, hU0]
      have hdV : δ vVec = 0 := by simp [δ, hv, hV0]
      rw [hdU, hdV]
      have hlin : (v * ((pu α + t * 1) ^ 2 - (pv α + t * 0) ^ 2) -
          2 * u * (pu α + t * 1) * (pv α + t * 0)) -
          2 * (v * ((pu α + 2 * t * 1) ^ 2 - (pv α + 2 * t * 0) ^ 2) -
            2 * u * (pu α + 2 * t * 1) * (pv α + 2 * t * 0)) +
          (v * ((pu α + 3 * t * 1) ^ 2 - (pv α + 3 * t * 0) ^ 2) -
            2 * u * (pu α + 3 * t * 1) * (pv α + 3 * t * 0)) = 2 * v * t ^ 2 := by ring
      rw [hlin]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hv) (pow_ne_zero 2 ht_pos.ne')
  by_cases h1 : Q t ≠ 0
  · exact ⟨γ t, ht1, (mem_liouvilleIndepOpenSet_iff _).mpr h1⟩
  · by_cases h2 : Q (2 * t) ≠ 0
    · exact ⟨γ (2 * t), ht2, (mem_liouvilleIndepOpenSet_iff _).mpr h2⟩
    · refine ⟨γ (3 * t), ht3, (mem_liouvilleIndepOpenSet_iff _).mpr fun h3 ↦ hcomb ?_⟩
      have h3' : Q (3 * t) = 0 := h3
      rw [not_not.mp h1, not_not.mp h2, h3']; ring

private theorem contMDiff_basicU :
    ContMDiff I2cot 𝓘(ℝ, ℝ) ∞
      (fun α : CotangentBundle I2 halfPlaneOpen ↦ coordU α.proj) :=
  (basicFunction coordU).contMDiff.congr fun α ↦ (basicFunction_apply coordU α).symm

private theorem contMDiff_basicV :
    ContMDiff I2cot 𝓘(ℝ, ℝ) ∞
      (fun α : CotangentBundle I2 halfPlaneOpen ↦ coordV α.proj) :=
  (basicFunction coordV).contMDiff.congr fun α ↦ (basicFunction_apply coordV α).symm

private theorem mdifferentiableAt_trace_one (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) :
    MDifferentiableAt I2cot 𝓘(ℝ, ℝ)
      (traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃))) α := by
  have heq : traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) =
      fun β ↦ 2 * a₁ + 8 * a₃ * halfPlaneHamiltonian β :=
    funext (trace_liouvilleFoulingMap_one A₀ B₀ a₁ a₃)
  rw [heq]
  exact ((contMDiff_const.add (contMDiff_const.mul halfPlaneHamiltonian.contMDiff)).mdifferentiable
    (by simp)) α

private theorem mdifferentiableAt_trace_two (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) :
    MDifferentiableAt I2cot 𝓘(ℝ, ℝ)
      (traceCotangentEnd (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2))
      α := by
  have heq : traceCotangentEnd
        (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2) =
      fun β ↦ (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2 +
        (4 * a₃ ^ 2 * (coordU β.proj ^ 2)⁻¹) *
          ((pu β ^ 2 - pv β ^ 2 + 2 * coordU β.proj ^ 3) ^ 2 +
            (2 * pu β * pv β + 2 * coordU β.proj ^ 2 * coordV β.proj) ^ 2) := by
    ext β
    rw [trace_liouvilleFoulingMap_two, coordU_apply, coordV_apply, div_eq_mul_inv]
  rw [heq]
  have h1 : ContMDiff I2cot 𝓘(ℝ, ℝ) ∞
      (fun β : CotangentBundle I2 halfPlaneOpen ↦ (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2) :=
    (contMDiff_const.add (contMDiff_const.mul halfPlaneHamiltonian.contMDiff)).pow 2
  have hinv : ContMDiff I2cot 𝓘(ℝ, ℝ) ∞
      (fun β : CotangentBundle I2 halfPlaneOpen ↦ (4 * a₃ ^ 2 : ℝ) * (coordU β.proj ^ 2)⁻¹) :=
    (contMDiff_const (c := (4 * a₃ ^ 2 : ℝ))).mul ((contMDiff_basicU.pow 2).inv₀ fun β ↦ by
      rw [coordU_apply]; exact pow_ne_zero 2 ((mem_halfPlaneOpen_iff β.proj.1).mp β.proj.2).ne')
  have hsq1 : ContMDiff I2cot 𝓘(ℝ, ℝ) ∞
      (fun β : CotangentBundle I2 halfPlaneOpen ↦
        (pu β ^ 2 - pv β ^ 2 + 2 * coordU β.proj ^ 3) ^ 2) :=
    (((pu.contMDiff.pow 2).sub (pv.contMDiff.pow 2)).add
      (contMDiff_const.mul (contMDiff_basicU.pow 3))).pow 2
  have hsq2 : ContMDiff I2cot 𝓘(ℝ, ℝ) ∞
      (fun β : CotangentBundle I2 halfPlaneOpen ↦
        (2 * pu β * pv β + 2 * coordU β.proj ^ 2 * coordV β.proj) ^ 2) :=
    (((contMDiff_const.mul pu.contMDiff).mul pv.contMDiff).add
      ((contMDiff_const.mul (contMDiff_basicU.pow 2)).mul contMDiff_basicV)).pow 2
  exact ((h1.add (hinv.mul (hsq1.add hsq2))).mdifferentiable (by simp)) α

private theorem mvfderiv_vertical_eq_of_hasDerivAt {f : CotangentBundle I2 halfPlaneOpen → ℝ}
    {α : CotangentBundle I2 halfPlaneOpen}
    (hf : MDifferentiableAt I2cot 𝓘(ℝ, ℝ) f α) (δ : E2 →L[ℝ] ℝ)
    {p₀ : E2 →L[ℝ] ℝ} (hp₀ : p₀ = α.2) {d : ℝ}
    (hd : HasDerivAt (fun t : ℝ ↦ f (mkHP α.proj (p₀ + t • δ))) d 0) :
    mvfderiv I2cot f α (ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ) δ) = d := by
  let _ : IsManifold I2 1 halfPlaneOpen := IsManifold.of_le (n := ∞) (by simp)
  have hp : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E2 →L[ℝ] ℝ) (fun t : ℝ ↦ p₀ + t • δ) 0
      (ContinuousLinearMap.toSpanSingleton ℝ δ) := by
    have hadd : (fun t : ℝ ↦ p₀ + t • δ) = fun t : ℝ ↦ (t • δ) + p₀ :=
      funext fun _ ↦ add_comm _ _
    have hder : HasDerivAt (fun t : ℝ ↦ t • δ + p₀) ((1 : ℝ) • δ) 0 :=
      ((hasDerivAt_id' (0 : ℝ)).smul_const δ).add_const p₀
    rw [one_smul] at hder
    exact hasMFDerivAt_iff_hasFDerivAt.mpr (hadd ▸ hder.hasFDerivAt)
  have hmk := CotangentBundle.hasMFDerivAt_mk (I := I2) α.proj hp
  have h0 : mkHP α.proj (p₀ + (0 : ℝ) • δ) = α := by
    cases α; exact congrArg (TotalSpace.mk' _ _) (by rw [zero_smul, add_zero]; exact hp₀)
  have hcomp := (h0.symm ▸ hf.hasMFDerivAt).comp 0 hmk
  have hcomp_mf := hcomp.mfderiv
  rw [h0] at hcomp_mf
  have heq : (mfderiv I2cot 𝓘(ℝ, ℝ) f α).comp
        ((ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ)).comp
          (ContinuousLinearMap.toSpanSingleton ℝ δ)) =
      ContinuousLinearMap.toSpanSingleton ℝ d :=
    hcomp_mf.symm.trans (hasMFDerivAt_iff_hasFDerivAt.mpr hd.hasFDerivAt).mfderiv
  have h1 := DFunLike.congr_fun heq (1 : ℝ)
  have hinr : ((ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ)).comp
      (ContinuousLinearMap.toSpanSingleton ℝ δ)) (1 : ℝ) =
      ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ) δ := by simp
  have h1' : (mfderiv I2cot 𝓘(ℝ, ℝ) f α)
      (((ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ)).comp
        (ContinuousLinearMap.toSpanSingleton ℝ δ)) (1 : ℝ)) = d :=
    h1.trans (one_smul ℝ d)
  rw [hinr] at h1'
  let w : TangentSpace I2cot α := ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ) δ
  change mvfderiv I2cot f α w = d
  rw [mvfderiv_apply_eq_mfderiv_apply]; exact h1'

private theorem mvfderiv_vertical_trace_one_two (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
    (α : CotangentBundle I2 halfPlaneOpen) (δ : E2 →L[ℝ] ℝ) :
    let u := α.proj.1 0
    let v := α.proj.1 1
    let p_u := pu α
    let p_v := pv α
    let δ₀ := δ !₂[(1 : ℝ), 0]
    let δ₁ := δ !₂[(0 : ℝ), 1]
    let W := ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ) δ
    let H₀ := halfPlaneHamiltonian α
    mvfderiv I2cot
        (traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃))) α W =
      16 * a₃ / u * (p_u * δ₀ + p_v * δ₁) ∧
    mvfderiv I2cot
        (traceCotangentEnd
          (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2)) α W =
      (a₁ + 4 * a₃ * H₀) * (16 * a₃ / u * (p_u * δ₀ + p_v * δ₁)) +
        (16 * a₃ ^ 2 / u ^ 2) *
          ((p_u * (p_u ^ 2 + p_v ^ 2) + 2 * u ^ 3 * p_u + 2 * u ^ 2 * v * p_v) * δ₀ +
            (p_v * (p_u ^ 2 + p_v ^ 2) - 2 * u ^ 3 * p_v + 2 * u ^ 2 * v * p_u) * δ₁) := by
  intro u v p_u p_v δ₀ δ₁ W H₀
  let p₀ : E2 →L[ℝ] ℝ := α.2
  have hp₀ : p₀ = α.2 := rfl
  let γ : ℝ → CotangentBundle I2 halfPlaneOpen := fun t ↦ mkHP α.proj (p₀ + t • δ)
  have hγ0 : γ 0 = α := by
    cases α; exact congrArg (TotalSpace.mk' _ _) (by rw [zero_smul, add_zero])
  have hpu_0 : pu (γ 0) = p_u := by rw [hγ0]
  have hpv_0 : pv (γ 0) = p_v := by rw [hγ0]
  have hpu_t (t : ℝ) : pu (γ t) = p_u + t * δ₀ := by
    let uVec : E2 := coordVecU α.proj
    have hp₀_u : p₀ uVec = p_u := (pu_apply α).symm
    rw [pu_apply]; change (p₀ + t • δ) uVec = p_u + t * δ₀
    rw [add_apply, smul_apply, smul_eq_mul, hp₀_u]
    exact congrArg (fun x : E2 ↦ p_u + t * δ x) (coordVecU_eq α.proj)
  have hpv_t (t : ℝ) : pv (γ t) = p_v + t * δ₁ := by
    let vVec : E2 := coordVecV α.proj
    have hp₀_v : p₀ vVec = p_v := (pv_apply α).symm
    rw [pv_apply]; change (p₀ + t • δ) vVec = p_v + t * δ₁
    rw [add_apply, smul_apply, smul_eq_mul, hp₀_v]
    exact congrArg (fun x : E2 ↦ p_v + t * δ x) (coordVecV_eq α.proj)
  have hd_pu : HasDerivAt (fun t ↦ pu (γ t)) δ₀ 0 := by
    simp_rw [hpu_t]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const δ₀).const_add p_u).congr_deriv (by simp)
  have hd_pv : HasDerivAt (fun t ↦ pv (γ t)) δ₁ 0 := by
    simp_rw [hpv_t]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const δ₁).const_add p_v).congr_deriv (by simp)
  have hH_t (t : ℝ) : halfPlaneHamiltonian (γ t) =
      (pu (γ t) ^ 2 + pv (γ t) ^ 2) / u + 2 * u ^ 2 + v ^ 2 := by
    rw [halfPlaneHamiltonian_apply, ← pu_apply, ← pv_apply]
  have hd_H : HasDerivAt (fun t ↦ halfPlaneHamiltonian (γ t))
      (2 / u * (p_u * δ₀ + p_v * δ₁)) 0 := by
    simp_rw [hH_t]
    have hsq := ((hd_pu.pow 2).add (hd_pv.pow 2)).div_const u
    have hadd := (hsq.add (hasDerivAt_const 0 (2 * u ^ 2))).add (hasDerivAt_const 0 (v ^ 2))
    refine hadd.congr_deriv ?_; rw [hpu_0, hpv_0]; ring
  have hd_f1 : HasDerivAt (fun t ↦ traceCotangentEnd
      (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) (γ t))
      (16 * a₃ / u * (p_u * δ₀ + p_v * δ₁)) 0 := by
    simp_rw [trace_liouvilleFoulingMap_one]
    exact ((hasDerivAt_const 0 (2 * a₁)).add (hd_H.const_mul (8 * a₃))).congr_deriv (by ring)
  have heval1 := mvfderiv_vertical_eq_of_hasDerivAt
    (mdifferentiableAt_trace_one A₀ B₀ a₁ a₃ α) δ hp₀ hd_f1
  have hd_f2 : HasDerivAt (fun t ↦ traceCotangentEnd
      (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2) (γ t))
      ((a₁ + 4 * a₃ * H₀) * (16 * a₃ / u * (p_u * δ₀ + p_v * δ₁)) +
        (16 * a₃ ^ 2 / u ^ 2) *
          ((p_u * (p_u ^ 2 + p_v ^ 2) + 2 * u ^ 3 * p_u + 2 * u ^ 2 * v * p_v) * δ₀ +
            (p_v * (p_u ^ 2 + p_v ^ 2) - 2 * u ^ 3 * p_v + 2 * u ^ 2 * v * p_u) * δ₁)) 0 := by
    simp_rw [trace_liouvilleFoulingMap_two]
    have hp1 : HasDerivAt (fun t ↦ (a₁ + 4 * a₃ * halfPlaneHamiltonian (γ t)) ^ 2)
        (2 * (a₁ + 4 * a₃ * H₀) * (4 * a₃ * (2 / u * (p_u * δ₀ + p_v * δ₁)))) 0 := by
      refine (((hd_H.const_mul (4 * a₃)).const_add a₁).pow 2).congr_deriv ?_
      rw [show halfPlaneHamiltonian (γ 0) = H₀ by rw [hγ0]]; ring
    have hX := (((hd_pu.pow 2).sub (hd_pv.pow 2)).add (hasDerivAt_const 0 (2 * u ^ 3))).pow 2
    have hY := (((hd_pu.const_mul 2).mul hd_pv).add (hasDerivAt_const 0 (2 * u ^ 2 * v))).pow 2
    refine (hp1.add ((hX.add hY).const_mul (4 * a₃ ^ 2 / u ^ 2))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, hpu_0, hpv_0]; ring
  exact ⟨heval1, mvfderiv_vertical_eq_of_hasDerivAt
    (mdifferentiableAt_trace_two A₀ B₀ a₁ a₃ α) δ hp₀ hd_f2⟩

/-- Functional independence of the trace first integrals `(Tr(L_{Ψ_T}), Tr(L_{Ψ_T}^2))` on the
dense open subset `liouvilleIndepOpenSet ⊆ T* M'` whenever `a₃ ≠ 0` (`ReebCosy.tex`, line 1620). -/
theorem linearIndependent_mvfderiv_trace_liouvilleFoulingMap
    (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0)
    {α : CotangentBundle I2 halfPlaneOpen} (hα : α ∈ liouvilleIndepOpenSet) :
    LinearIndependent ℝ
      ![mvfderiv I2cot
          (traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃))) α,
        mvfderiv I2cot
          (traceCotangentEnd
            (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2)) α] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let f₁ := mvfderiv I2cot
    (traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃))) α
  let f₂ := mvfderiv I2cot
    (traceCotangentEnd (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2)) α
  rw [Fin.sum_univ_two] at hg
  change g 0 • f₁ + g 1 • f₂ = 0 at hg
  let W₀ : TangentSpace I2cot α :=
    ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ) (EuclideanSpace.proj 0 : E2 →L[ℝ] ℝ)
  let W₁ : TangentSpace I2cot α :=
    ContinuousLinearMap.inr ℝ E2 (E2 →L[ℝ] ℝ) (EuclideanSpace.proj 1 : E2 →L[ℝ] ℝ)
  have hW₀ := congrArg (fun φ ↦ φ W₀) hg
  have hW₁ := congrArg (fun φ ↦ φ W₁) hg
  simp only [add_apply, smul_apply, smul_eq_mul, zero_apply] at hW₀ hW₁
  have hv₀ := mvfderiv_vertical_trace_one_two A₀ B₀ a₁ a₃ α (EuclideanSpace.proj 0)
  have hv₁ := mvfderiv_vertical_trace_one_two A₀ B₀ a₁ a₃ α (EuclideanSpace.proj 1)
  change f₁ W₀ = _ ∧ f₂ W₀ = _ at hv₀
  change f₁ W₁ = _ ∧ f₂ W₁ = _ at hv₁
  simp only [PiLp.proj_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv₀ hv₁
  let u := α.proj.1 0
  let v := α.proj.1 1
  let p_u := pu α
  let p_v := pv α
  have hu : u ≠ 0 := ((mem_halfPlaneOpen_iff α.proj.1).mp α.proj.2).ne'
  have hloc : v * (p_u ^ 2 - p_v ^ 2) - 2 * u * p_u * p_v ≠ 0 :=
    (mem_liouvilleIndepOpenSet_iff α).mp hα
  have hdet : f₁ W₀ * f₂ W₁ - f₁ W₁ * f₂ W₀ =
      (512 * a₃ ^ 3 / u) * (v * (p_u ^ 2 - p_v ^ 2) - 2 * u * p_u * p_v) := by
    have hu' : α.proj.1 0 ≠ 0 := hu
    dsimp only [u, v, p_u, p_v]
    rw [hv₀.1, hv₀.2, hv₁.1, hv₁.2]; field_simp [hu']; ring
  have hdet_ne : f₁ W₀ * f₂ W₁ - f₁ W₁ * f₂ W₀ ≠ 0 := by
    rw [hdet]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 ha₃)) hu) hloc
  have hg0_mul : (f₁ W₀ * f₂ W₁ - f₁ W₁ * f₂ W₀) * g 0 = 0 := by
    linear_combination f₂ W₁ * hW₀ - f₂ W₀ * hW₁
  have hg1_mul : (f₁ W₀ * f₂ W₁ - f₁ W₁ * f₂ W₀) * g 1 = 0 := by
    linear_combination -f₁ W₁ * hW₀ + f₁ W₀ * hW₁
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hg0_mul).resolve_left hdet_ne
  have hg1 : g 1 = 0 := (mul_eq_zero.mp hg1_mul).resolve_left hdet_ne
  intro i; fin_cases i <;> [exact hg0; exact hg1]

/-- Functional independence of the paper's half-scaled integrals `(f₁, f₂)` (`ReebCosy.tex`,
lines 1589–1620) on `liouvilleIndepOpenSet` when `a₃ ≠ 0`. -/
theorem linearIndependent_mvfderiv_liouville_f1_f2 (a₁ : ℝ) {a₃ : ℝ} (ha₃ : a₃ ≠ 0)
    {α : CotangentBundle I2 halfPlaneOpen} (hα : α ∈ liouvilleIndepOpenSet) :
    LinearIndependent ℝ
      ![mvfderiv I2cot (fun β ↦ a₁ + 4 * a₃ * halfPlaneHamiltonian β) α,
        mvfderiv I2cot
          (fun β ↦ (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2 +
            (2 * a₃ ^ 2 / β.proj.1 0 ^ 2) *
              ((pu β ^ 2 - pv β ^ 2 + 2 * β.proj.1 0 ^ 3) ^ 2 +
                (2 * pu β * pv β + 2 * β.proj.1 0 ^ 2 * β.proj.1 1) ^ 2)) α] := by
  have hd1 : mvfderiv I2cot (fun β ↦ a₁ + 4 * a₃ * halfPlaneHamiltonian β) α =
      (2⁻¹ : ℝ) • mvfderiv I2cot
        (traceCotangentEnd (foulingOperator (liouvilleFoulingMap 0 0 a₁ a₃))) α := by
    rw [liouville_f1_eq, mvfderiv_const_smul_field]
  have hd2 : mvfderiv I2cot
        (fun β ↦ (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2 +
          (2 * a₃ ^ 2 / β.proj.1 0 ^ 2) *
            ((pu β ^ 2 - pv β ^ 2 + 2 * β.proj.1 0 ^ 3) ^ 2 +
              (2 * pu β * pv β + 2 * β.proj.1 0 ^ 2 * β.proj.1 1) ^ 2)) α =
      (2⁻¹ : ℝ) • mvfderiv I2cot
        (traceCotangentEnd
          (cotangentEndPow (foulingOperator (liouvilleFoulingMap 0 0 a₁ a₃)) 2)) α := by
    rw [liouville_f2_eq, mvfderiv_const_smul_field]
  have hli := (linearIndependent_mvfderiv_trace_liouvilleFoulingMap 0 0 a₁ ha₃ hα).units_smul
    (fun _ : Fin 2 ↦ Units.mk0 (2⁻¹ : ℝ) (by norm_num))
  have heq :
      ![mvfderiv I2cot (fun β ↦ a₁ + 4 * a₃ * halfPlaneHamiltonian β) α,
        mvfderiv I2cot
          (fun β ↦ (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian β) ^ 2 +
            (2 * a₃ ^ 2 / β.proj.1 0 ^ 2) *
              ((pu β ^ 2 - pv β ^ 2 + 2 * β.proj.1 0 ^ 3) ^ 2 +
                (2 * pu β * pv β + 2 * β.proj.1 0 ^ 2 * β.proj.1 1) ^ 2)) α] =
      (fun _ : Fin 2 ↦ Units.mk0 (2⁻¹ : ℝ) (by norm_num)) •
        ![mvfderiv I2cot
            (traceCotangentEnd (foulingOperator (liouvilleFoulingMap 0 0 a₁ a₃))) α,
          mvfderiv I2cot
            (traceCotangentEnd
              (cotangentEndPow (foulingOperator (liouvilleFoulingMap 0 0 a₁ a₃)) 2)) α] :=
    funext fun i ↦ by fin_cases i <;> [exact hd1; exact hd2]
  exact heq ▸ hli

end TraceFirstIntegralsAndIndependence

/-! ### Verified Section 7 formalization-note counterexamples (standard Lean axioms only) -/

section Section7FormalizationNotes

/-- **Section 7 Formalization Note (`ReebCosy.tex`, lines 1581–1585)**: `A₀ = 0, B₀ = u⁻¹`
satisfies `B₀ + u (∂_u B₀ - ∂_v A₀) = 0` globally on `M'`, yet the printed L1581–1582 map
`liouvilleFoulingMap` (missing the metric factor `u / 2` on `A₀, B₀`) is NOT a fouling map,
whereas `liouvilleVecFoulingMap` (restoring `u / 2`) IS a fouling map for all `a₁, a₃ : ℝ`. -/
theorem erratum_sec7_T0_L1581_L1585 :
    ∃ A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯,
      (∀ p : halfPlaneOpen, B₀ p + p.1 0 * (partialU B₀ p - partialV A₀ p) = 0) ∧
        (∀ a₁ a₃ : ℝ, ¬ IsFoulingMap halfPlaneHamiltonian (liouvilleFoulingMap A₀ B₀ a₁ a₃)) ∧
        (∀ a₁ a₃ : ℝ, IsFoulingMap halfPlaneHamiltonian (liouvilleVecFoulingMap A₀ B₀ a₁ a₃)) := by
  have hcond : ∀ p : halfPlaneOpen,
      invCoordU p + p.1 0 * (partialU invCoordU p - partialV (0 : C^∞⟮I2, halfPlaneOpen; ℝ⟯) p) =
        0 := fun p ↦ by
    have hp : p.1 0 ≠ 0 := ((mem_halfPlaneOpen_iff p.1).mp p.2).ne'
    rw [invCoordU_apply, partialU_invCoordU, partialV_zero_map]; field_simp [hp]; ring
  refine ⟨0, invCoordU, hcond, fun a₁ a₃ h ↦ ?_, fun a₁ a₃ ↦
    (isFoulingMap_liouvilleVecFoulingMap_iff 0 invCoordU a₁ a₃).mpr hcond⟩
  rw [isFoulingMap_liouvilleFoulingMap_iff] at h
  have hp := congrFun h (halfPlanePt 1 0 one_pos)
  simp only [Pi.sub_apply, Pi.zero_apply, partialU_invCoordU, partialV_zero_map] at hp
  norm_num at hp

/-- **Section 7 Formalization Note (`ReebCosy.tex`, lines 1589–1593)**: the true trace of
`L_{Ψ_T}` is `2 (a₁ + 4 a₃ H)`, not `a₁ + 4 a₃ H` (missing factor of `2`). Witness:
`A₀ = B₀ = 0, a₁ = 1, a₃ = 0`. -/
theorem erratum_sec7_f1_L1589 :
    ∃ (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
      (α : CotangentBundle I2 halfPlaneOpen),
      partialU B₀ - partialV A₀ = 0 ∧
        (∀ p : halfPlaneOpen, B₀ p + p.1 0 * (partialU B₀ p - partialV A₀ p) = 0) ∧
        traceCotangentEnd (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) α ≠
          a₁ + 4 * a₃ * halfPlaneHamiltonian α := by
  refine ⟨0, 0, 1, 0, mkHP (halfPlanePt 1 0 one_pos) 0, partialU_zero_sub_partialV_zero,
    fun p ↦ by rw [partialU_zero_map, partialV_zero_map]; simp, ?_⟩
  rw [trace_liouvilleFoulingMap_one]; norm_num

/-- **Section 7 Formalization Note (`ReebCosy.tex`, lines 1596–1619)**: the true trace of
`L_{Ψ_T}^2` is twice the stated formula `f₂` (missing factor of `2`). Witness:
`A₀ = B₀ = 0, a₁ = 1, a₃ = 0`. -/
theorem erratum_sec7_f2_L1596 :
    ∃ (A₀ B₀ : C^∞⟮I2, halfPlaneOpen; ℝ⟯) (a₁ a₃ : ℝ)
      (α : CotangentBundle I2 halfPlaneOpen),
      partialU B₀ - partialV A₀ = 0 ∧
        (∀ p : halfPlaneOpen, B₀ p + p.1 0 * (partialU B₀ p - partialV A₀ p) = 0) ∧
        traceCotangentEnd
            (cotangentEndPow (foulingOperator (liouvilleFoulingMap A₀ B₀ a₁ a₃)) 2) α ≠
          (2⁻¹ : ℝ) * (a₁ + 4 * a₃ * halfPlaneHamiltonian α) ^ 2 +
            (2 * a₃ ^ 2 / α.proj.1 0 ^ 2) *
              ((pu α ^ 2 - pv α ^ 2 + 2 * α.proj.1 0 ^ 3) ^ 2 +
                (2 * pu α * pv α + 2 * α.proj.1 0 ^ 2 * α.proj.1 1) ^ 2) := by
  refine ⟨0, 0, 1, 0, mkHP (halfPlanePt 1 0 one_pos) 0, partialU_zero_sub_partialV_zero,
    fun p ↦ by rw [partialU_zero_map, partialV_zero_map]; simp, ?_⟩
  rw [trace_liouvilleFoulingMap_two]; norm_num

end Section7FormalizationNotes

end Papers.arxiv_2607_17407
