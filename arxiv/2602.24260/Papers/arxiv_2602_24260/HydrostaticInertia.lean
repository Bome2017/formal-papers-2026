module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Goodman, Leonardo Colombo, Juan
   Giribet, "Observer-Based Estimation and Hydrostatic Inertia Modeling for Cooperative
   Transport of Variable-Inertia Loads with Quadrotors", arXiv:2602.24260 (v1),
   https://arxiv.org/abs/2602.24260. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2602_24260.Defs
public import PaperLib.Dynamics.RigidBody.ContinuousInertia
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite

/-! # Hydrostatic Inertia Modeling and Measure-Theoretic Fill-Level Uniqueness

Formalizes the hydrostatic fill-level geometry and continuous parallel-axis theorem from
Section III-B (Eqs. (29)–(30)) of `arXiv:2602.24260v1` under standard Lean axioms:

1. **Fill level, body-frame gravity direction, and hydrostatic fluid region**:
   `fillLevel`, `fluidVolume`, `mul_fluidVolume_fillLevel`, `bodyGravityDir`,
   `dotProduct_bodyGravityDir_self`, `bodyGravityDir_ne_zero`, `bodyGravityDirVec3`,
   `norm_sq_bodyGravityDirVec3`, `bodyGravityDirVec3_ne_zero`, `fluidRegion`, `fluidRegionVol`,
   `fluidRegionVol_nonneg`, `fluidRegionVol_le_tankVol`, `fluidRegionVol_bounds`, and
   `monotone_fluidRegionVol`.
2. **Measure-theoretic continuity and geometric strict monotonicity**:
   `volume_hyperplane_eq_zero`, `continuous_fluidRegionVol`,
   `strictMonoOn_fluidRegionVol_of_isOpen_isConnected`, `existsUnique_fluidRegionVol_eq`,
   and `existsUnique_fluidRegionVol_eq_open`, proving existence and uniqueness of the
   hydrostatic fill height $h^*$ solely from geometric hypotheses on the cavity $\mathcal{T}$.
3. **Continuous moment of inertia tensor and parallel-axis theorem**:
   `combinedCenterOfMass`, `combinedCenterOfMass_eq_setCOM`,
   `parallelAxis_combinedLoadInertia`, and `posSemidef_fluidRegion_inertiaTensor`. -/

public section

noncomputable section

namespace Papers.arxiv_2602_24260

open Filter Matrix MeasureTheory Topology
open scoped Matrix RealInnerProductSpace

/-! ## 1. Hydrostatic Fill Level and Fluid Region Volume -/

/-- Fill level $\sigma = (m - m_{\mathcal{T}}) / (\rho V_{\mathcal{T}})$
(Section III-B, Eq. (29)). -/
def fillLevel (m mT ρ VT : ℝ) : ℝ :=
  (m - mT) / (ρ * VT)

theorem fillLevel_def (m mT ρ VT : ℝ) : fillLevel m mT ρ VT = (m - mT) / (ρ * VT) := by rfl

/-- Fluid volume $V_{\mathcal{F}} = \sigma V_{\mathcal{T}}$ (Section III-B). -/
def fluidVolume (σ VT : ℝ) : ℝ :=
  σ * VT

theorem fluidVolume_def (σ VT : ℝ) : fluidVolume σ VT = σ * VT := by rfl

/-- Fundamental mass-volume relation
$\rho \, V_{\mathcal{F}}(\sigma, V_{\mathcal{T}}) = m - m_{\mathcal{T}}$. -/
theorem mul_fluidVolume_fillLevel {m mT ρ VT : ℝ} (hρ : ρ ≠ 0) (hVT : VT ≠ 0) :
    ρ * fluidVolume (fillLevel m mT ρ VT) VT = m - mT := by
  rw [fluidVolume_def, fillLevel_def]
  field_simp

/-- Body-frame gravity direction $g_L := -R_L^T e_3$ (Section III-B). -/
def bodyGravityDir (RL : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  -(RLᵀ *ᵥ e3Vec)

theorem bodyGravityDir_def (RL : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyGravityDir RL = -(RLᵀ *ᵥ e3Vec) := by rfl

/-- For $R_L \in \mathrm{SO}(3)$, the body-frame gravity direction has unit Euclidean length. -/
theorem dotProduct_bodyGravityDir_self {RL : Matrix (Fin 3) (Fin 3) ℝ}
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    bodyGravityDir RL ⬝ᵥ bodyGravityDir RL = 1 := by
  rw [bodyGravityDir_def]
  have hRRt : RL * RLᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hRL.1
  rw [neg_dotProduct_neg, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, hRRt, one_mulVec,
    dotProduct_e3Vec_self]

/-- For $R_L \in \mathrm{SO}(3)$, the body-frame gravity direction is nonzero. -/
theorem bodyGravityDir_ne_zero {RL : Matrix (Fin 3) (Fin 3) ℝ}
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    bodyGravityDir RL ≠ 0 := by
  intro h
  have h1 := dotProduct_bodyGravityDir_self hRL
  simp [h] at h1

/-- Body-frame gravity direction $g_L := -R_L^T e_3$ as a Euclidean vector in $\mathbb{R}^3$. -/
def bodyGravityDirVec3 (RL : Matrix (Fin 3) (Fin 3) ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (bodyGravityDir RL)

theorem bodyGravityDirVec3_def (RL : Matrix (Fin 3) (Fin 3) ℝ) :
    bodyGravityDirVec3 RL = WithLp.toLp 2 (bodyGravityDir RL) := by rfl

/-- For $R_L \in \mathrm{SO}(3)$, `bodyGravityDirVec3 RL` has unit squared Euclidean norm. -/
theorem norm_sq_bodyGravityDirVec3 {RL : Matrix (Fin 3) (Fin 3) ℝ}
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖bodyGravityDirVec3 RL‖ ^ 2 = 1 := by
  rw [bodyGravityDirVec3_def, EuclideanSpace.real_norm_sq_eq]
  simpa [dotProduct, Fin.sum_univ_three, sq] using dotProduct_bodyGravityDir_self hRL

/-- For $R_L \in \mathrm{SO}(3)$, `bodyGravityDirVec3 RL` has unit Euclidean norm. -/
theorem norm_bodyGravityDirVec3 {RL : Matrix (Fin 3) (Fin 3) ℝ}
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ‖bodyGravityDirVec3 RL‖ = 1 := by
  nlinarith [norm_nonneg (bodyGravityDirVec3 RL), norm_sq_bodyGravityDirVec3 hRL]

/-- For $R_L \in \mathrm{SO}(3)$, `bodyGravityDirVec3 RL` is nonzero. -/
theorem bodyGravityDirVec3_ne_zero {RL : Matrix (Fin 3) (Fin 3) ℝ}
    (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    bodyGravityDirVec3 RL ≠ 0 := by
  intro h
  have h1 := norm_sq_bodyGravityDirVec3 hRL
  simp [h] at h1

/-- Hydrostatic fluid region $\mathcal{F}_h(\mathcal{T}, g_L, h)$ (Section III-B, Eq. (30)). -/
def fluidRegion (Tcav : Set (EuclideanSpace ℝ (Fin 3)))
    (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ ≤ h}

theorem fluidRegion_def (Tcav : Set (EuclideanSpace ℝ (Fin 3)))
    (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    fluidRegion Tcav gL h = Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ ≤ h} := by rfl

/-- Real Lebesgue volume $\mathrm{Vol}(\mathcal{F}_h)$ of the hydrostatic fluid region. -/
def fluidRegionVol (Tcav : Set (EuclideanSpace ℝ (Fin 3)))
    (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) : ℝ :=
  volume.real (fluidRegion Tcav gL h)

theorem fluidRegionVol_def (Tcav : Set (EuclideanSpace ℝ (Fin 3)))
    (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    fluidRegionVol Tcav gL h = volume.real (fluidRegion Tcav gL h) := by rfl

/-- The hydrostatic fluid region volume is always nonnegative. -/
theorem fluidRegionVol_nonneg (Tcav : Set (EuclideanSpace ℝ (Fin 3)))
    (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    0 ≤ fluidRegionVol Tcav gL h :=
  measureReal_nonneg

/-- For a finite-volume cavity $\mathcal{T}$,
$\mathrm{Vol}(\mathcal{F}_h) \le \mathrm{Vol}(\mathcal{T})$. -/
theorem fluidRegionVol_le_tankVol {Tcav : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : volume Tcav ≠ ⊤) (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    fluidRegionVol Tcav gL h ≤ volume.real Tcav :=
  measureReal_mono Set.inter_subset_left hfin

/-- Combined volume bounds $0 \le \mathrm{Vol}(\mathcal{F}_h) \le \mathrm{Vol}(\mathcal{T})$. -/
theorem fluidRegionVol_bounds {Tcav : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : volume Tcav ≠ ⊤) (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    0 ≤ fluidRegionVol Tcav gL h ∧ fluidRegionVol Tcav gL h ≤ volume.real Tcav :=
  ⟨fluidRegionVol_nonneg Tcav gL h, fluidRegionVol_le_tankVol hfin gL h⟩

/-- Monotonicity of $h \mapsto \mathrm{Vol}(\mathcal{F}_h)$ for a finite-volume cavity. -/
theorem monotone_fluidRegionVol {Tcav : Set (EuclideanSpace ℝ (Fin 3))}
    (hfin : volume Tcav ≠ ⊤) (gL : EuclideanSpace ℝ (Fin 3)) :
    Monotone (fluidRegionVol Tcav gL) := fun _ _ hh ↦
  measureReal_mono (Set.inter_subset_inter_right Tcav fun _ hx ↦ le_trans hx hh)
    (ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left))

/-! ## 2. Measure-Theoretic Continuity and Geometric Uniqueness of the Fill Height -/

/-- Any affine hyperplane $\{x \in \mathbb{R}^3 \mid \langle g_L, x\rangle = h\}$ with $g_L \ne 0$
has three-dimensional Lebesgue measure zero. -/
theorem volume_hyperplane_eq_zero {gL : EuclideanSpace ℝ (Fin 3)} (hgL : gL ≠ 0) (h : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ = h} = 0 := by
  let φ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ := (innerSL ℝ gL).toLinearMap
  have hφ : ∀ x : EuclideanSpace ℝ (Fin 3), φ x = ⟪gL, x⟫ := fun x ↦
    innerSL_apply_apply ℝ gL x
  have hgg : ⟪gL, gL⟫ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hgL)
  let c : EuclideanSpace ℝ (Fin 3) := (h / ⟪gL, gL⟫) • gL
  have hφc : ⟪gL, c⟫ = h := by
    simp only [c, inner_smul_right]
    exact div_mul_cancel₀ h hgg
  have hker_ne_top : LinearMap.ker φ ≠ ⊤ := by
    intro htop
    have hmem : gL ∈ LinearMap.ker φ := htop.symm ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, hφ] at hmem
    exact hgg hmem
  have hset :
      {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ = h} =
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ x + (-c)) ⁻¹'
          (LinearMap.ker φ : Set (EuclideanSpace ℝ (Fin 3))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, LinearMap.mem_ker,
      hφ, inner_add_right, inner_neg_right, hφc]
    constructor <;> intro hx <;> linarith
  rw [hset, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (LinearMap.ker φ) hker_ne_top

/-- For a measurable finite-volume cavity $\mathcal{T}$ and nonzero $g_L \in \mathbb{R}^3$,
the fluid-region volume $h \mapsto \mathrm{Vol}(\mathcal{F}_h)$ is continuous on $\mathbb{R}$. -/
theorem continuous_fluidRegionVol {Tcav : Set (EuclideanSpace ℝ (Fin 3))}
    (hmeas : MeasurableSet Tcav) (hfin : volume Tcav ≠ ⊤)
    {gL : EuclideanSpace ℝ (Fin 3)} (hgL : gL ≠ 0) :
    Continuous (fluidRegionVol Tcav gL) := by
  rw [continuous_iff_continuousAt]
  intro h₀
  have hmono : Monotone (fluidRegionVol Tcav gL) := monotone_fluidRegionVol hfin gL
  have hfin_reg : ∀ h : ℝ, volume (fluidRegion Tcav gL h) ≠ ⊤ := fun h ↦
    ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
  let a : ℕ → ℝ := fun n ↦ h₀ + 1 / ((n : ℝ) + 1)
  let b : ℕ → ℝ := fun n ↦ h₀ - 1 / ((n : ℝ) + 1)
  have ha_anti : Antitone fun n ↦ fluidRegion Tcav gL (a n) := by
    intro m n hmn
    refine Set.inter_subset_inter_right Tcav fun x hx ↦ ?_
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hx' : ⟪gL, x⟫ ≤ a n := hx
    exact Set.mem_ofPred_eq.mpr (le_trans hx' (by
      dsimp only [a]; linarith [one_div_le_one_div_of_le hpos hle]))
  have hb_mono : Monotone fun n ↦ fluidRegion Tcav gL (b n) := by
    intro m n hmn
    refine Set.inter_subset_inter_right Tcav fun x hx ↦ ?_
    have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hx' : ⟪gL, x⟫ ≤ b m := hx
    exact Set.mem_ofPred_eq.mpr (le_trans hx' (by
      dsimp only [b]; linarith [one_div_le_one_div_of_le hpos hle]))
  have hiInter : (⋂ n : ℕ, fluidRegion Tcav gL (a n)) = fluidRegion Tcav gL h₀ := by
    ext x
    simp only [Set.mem_iInter, fluidRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, a]
    constructor
    · intro hx
      refine ⟨(hx 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      linarith [(hx n).2]
    · intro ⟨hxT, hxh⟩ n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hxT, by linarith⟩
  have hiUnion :
      (⋃ n : ℕ, fluidRegion Tcav gL (b n)) =
        Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ < h₀} := by
    ext x
    simp only [Set.mem_iUnion, fluidRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, b]
    constructor
    · rintro ⟨n, hxT, hxh⟩
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      exact ⟨hxT, by linarith⟩
    · rintro ⟨hxT, hxh⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hxh)
      exact ⟨n, hxT, by linarith⟩
  have hright_meas :
      Tendsto (fun n ↦ volume (fluidRegion Tcav gL (a n))) atTop
        (𝓝 (volume (fluidRegion Tcav gL h₀))) := by
    have hnull : ∀ n : ℕ, NullMeasurableSet (fluidRegion Tcav gL (a n)) volume := fun n ↦
      (hmeas.inter (isClosed_le (innerSL ℝ gL).continuous continuous_const).measurableSet
        ).nullMeasurableSet
    have h := tendsto_measure_iInter_atTop hnull ha_anti ⟨0, hfin_reg (a 0)⟩
    rw [hiInter] at h
    exact h
  have hlt_eq :
      volume (Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ < h₀}) =
        volume (fluidRegion Tcav gL h₀) := by
    refine le_antisymm
      (measure_mono (Set.inter_subset_inter_right Tcav fun _ hx ↦
        Set.mem_ofPred_eq.mpr (le_of_lt hx))) ?_
    have hsub :
        fluidRegion Tcav gL h₀ ⊆
          (Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ < h₀}) ∪
            {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ = h₀} := by
      intro x ⟨hxT, hxh⟩
      rcases lt_or_eq_of_le (Set.mem_ofPred_eq.mp hxh) with hlt | heq
      · exact Or.inl ⟨hxT, hlt⟩
      · exact Or.inr heq
    calc
      volume (fluidRegion Tcav gL h₀)
          ≤ volume ((Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ < h₀}) ∪
              {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ = h₀}) :=
            measure_mono hsub
      _ ≤ volume (Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ < h₀}) +
            volume {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ = h₀} := measure_union_le _ _
      _ = volume (Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ < h₀}) := by
            rw [volume_hyperplane_eq_zero hgL h₀, add_zero]
  have hleft_meas :
      Tendsto (fun n ↦ volume (fluidRegion Tcav gL (b n))) atTop
        (𝓝 (volume (fluidRegion Tcav gL h₀))) := by
    have h := tendsto_measure_iUnion_atTop (μ := volume) hb_mono
    rw [hiUnion, hlt_eq] at h
    exact h
  have hright :
      Tendsto (fun n ↦ fluidRegionVol Tcav gL (a n)) atTop (𝓝 (fluidRegionVol Tcav gL h₀)) :=
    (ENNReal.tendsto_toReal (hfin_reg h₀)).comp hright_meas
  have hleft :
      Tendsto (fun n ↦ fluidRegionVol Tcav gL (b n)) atTop (𝓝 (fluidRegionVol Tcav gL h₀)) :=
    (ENNReal.tendsto_toReal (hfin_reg h₀)).comp hleft_meas
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hright) ε hε
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hleft) ε hε
  let N := max N₁ N₂
  refine ⟨1 / ((N : ℝ) + 1), by positivity, fun h hh ↦ ?_⟩
  rw [Real.dist_eq] at hh ⊢
  have hlo : b N ≤ h := by
    dsimp only [b]
    linarith [(abs_lt.mp hh).1]
  have hhi : h ≤ a N := by
    dsimp only [a]
    linarith [(abs_lt.mp hh).2]
  have h1 : fluidRegionVol Tcav gL (b N) ≤ fluidRegionVol Tcav gL h := hmono hlo
  have h2 : fluidRegionVol Tcav gL h ≤ fluidRegionVol Tcav gL (a N) := hmono hhi
  have hrN := hN₁ N (le_max_left _ _)
  have hlN := hN₂ N (le_max_right _ _)
  rw [Real.dist_eq] at hrN hlN
  rw [abs_lt]
  constructor <;> linarith [(abs_lt.mp hrN).2, (abs_lt.mp hlN).1]

/-- Geometric boundary and strict-monotonicity properties of $h \mapsto \mathrm{Vol}(\mathcal{F}_h)$
for an open, connected, bounded cavity $\mathcal{T} \subset \mathbb{R}^3$ and $g_L \ne 0$. -/
theorem strictMonoOn_fluidRegionVol_of_isOpen_isConnected
    {Tcav : Set (EuclideanSpace ℝ (Fin 3))} (hopen : IsOpen Tcav) (hconn : IsConnected Tcav)
    (hbdd : Bornology.IsBounded Tcav) {gL : EuclideanSpace ℝ (Fin 3)} (hgL : gL ≠ 0) :
    let S := (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪gL, x⟫) '' Tcav
    sInf S < sSup S ∧
      fluidRegionVol Tcav gL (sInf S) = 0 ∧
      fluidRegionVol Tcav gL (sSup S) = volume.real Tcav ∧
      StrictMonoOn (fluidRegionVol Tcav gL) (Set.Icc (sInf S) (sSup S)) := by
  intro S
  have hSne : S.Nonempty := hconn.nonempty.image _
  have hSbdd : Bornology.IsBounded S := (innerSL ℝ gL).lipschitzWith.isBounded_image hbdd
  have hBddBelow : BddBelow S := hSbdd.bddBelow
  have hBddAbove : BddAbove S := hSbdd.bddAbove
  have hfin : volume Tcav ≠ ⊤ := hbdd.measure_lt_top.ne
  have hlt : sInf S < sSup S := by
    obtain ⟨x₀, hx₀⟩ := hconn.nonempty
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hnorm_pos : 0 < ‖gL‖ := norm_pos_iff.mpr hgL
    let t : ℝ := r / (2 * ‖gL‖)
    have ht_pos : 0 < t := by positivity
    have hnorm_smul : ‖t • gL‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]
      have : r / (2 * ‖gL‖) * ‖gL‖ = r / 2 := by field_simp
      linarith
    have hx_minus : x₀ - t • gL ∈ Tcav := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hnorm_smul
    have hx_plus : x₀ + t • gL ∈ Tcav := hr_sub <| by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact hnorm_smul
    have h1 : sInf S ≤ ⟪gL, x₀ - t • gL⟫ := csInf_le hBddBelow ⟨x₀ - t • gL, hx_minus, rfl⟩
    have h2 : ⟪gL, x₀ + t • gL⟫ ≤ sSup S := le_csSup hBddAbove ⟨x₀ + t • gL, hx_plus, rfl⟩
    have hgg : 0 < ⟪gL, gL⟫ := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos hnorm_pos
    have hdiff : ⟪gL, x₀ - t • gL⟫ < ⟪gL, x₀ + t • gL⟫ := by
      simp only [inner_sub_right, inner_add_right, inner_smul_right]
      nlinarith
    linarith
  have hmin_vol : fluidRegionVol Tcav gL (sInf S) = 0 := by
    have hsub :
        fluidRegion Tcav gL (sInf S) ⊆ {x : EuclideanSpace ℝ (Fin 3) | ⟪gL, x⟫ = sInf S} := by
      intro x ⟨hxT, hle⟩
      exact le_antisymm hle (csInf_le hBddBelow ⟨x, hxT, rfl⟩)
    have hzero : volume (fluidRegion Tcav gL (sInf S)) = 0 :=
      measure_mono_null hsub (volume_hyperplane_eq_zero hgL (sInf S))
    simp [fluidRegionVol, measureReal_def, hzero]
  have hmax_vol : fluidRegionVol Tcav gL (sSup S) = volume.real Tcav := by
    have heq : fluidRegion Tcav gL (sSup S) = Tcav := by
      ext x
      simp only [fluidRegion, Set.mem_inter_iff, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro hxT
      exact le_csSup hBddAbove ⟨x, hxT, rfl⟩
    simp [fluidRegionVol, heq]
  have hstrict : StrictMonoOn (fluidRegionVol Tcav gL) (Set.Icc (sInf S) (sSup S)) := by
    intro h₁ hh₁ h₂ hh₂ h₁₂
    let hm : ℝ := (h₁ + h₂) / 2
    have hmin_lt_hm : sInf S < hm := by dsimp only [hm]; linarith [hh₁.1]
    have hm_lt_max : hm < sSup S := by dsimp only [hm]; linarith [hh₂.2]
    obtain ⟨y₁, hy₁S, hy₁_lt⟩ := exists_lt_of_csInf_lt hSne hmin_lt_hm
    obtain ⟨y₂, hy₂S, hm_lt_y₂⟩ := exists_lt_of_lt_csSup hSne hm_lt_max
    have hSconn : IsConnected S :=
      hconn.image _ (innerSL ℝ gL).continuous.continuousOn
    have hhmS : hm ∈ S :=
      hSconn.isPreconnected.ordConnected.out hy₁S hy₂S ⟨hy₁_lt.le, hm_lt_y₂.le⟩
    obtain ⟨x₀, hx₀T, hx₀_eq⟩ := hhmS
    dsimp only at hx₀_eq
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      Tcav ∩ {x : EuclideanSpace ℝ (Fin 3) | h₁ < ⟪gL, x⟫ ∧ ⟪gL, x⟫ < h₂}
    have hU_open : IsOpen U :=
      hopen.inter ((isOpen_lt continuous_const (innerSL ℝ gL).continuous).inter
        (isOpen_lt (innerSL ℝ gL).continuous continuous_const))
    have hU_ne : U.Nonempty := ⟨x₀, hx₀T, by dsimp only [hm] at hx₀_eq; linarith,
      by dsimp only [hm] at hx₀_eq; linarith⟩
    have hU_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
    have hdisj : Disjoint (fluidRegion Tcav gL h₁) U := by
      rw [Set.disjoint_left]
      intro x hx₁ hxU
      have h1 : ⟪gL, x⟫ ≤ h₁ := hx₁.2
      have h2 : h₁ < ⟪gL, x⟫ := hxU.2.1
      linarith
    have hsub : fluidRegion Tcav gL h₁ ∪ U ⊆ fluidRegion Tcav gL h₂ := by
      intro x hx
      rcases hx with ⟨hxT, hle⟩ | ⟨hxT, _, hlt'⟩
      · exact ⟨hxT, le_trans hle h₁₂.le⟩
      · exact ⟨hxT, hlt'.le⟩
    have hU_meas : MeasurableSet U := hU_open.measurableSet
    have hfin₁ : volume (fluidRegion Tcav gL h₁) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
    have hfin₂ : volume (fluidRegion Tcav gL h₂) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
    have hfinU : volume U ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono Set.inter_subset_left)
    have hadd_le :
        volume (fluidRegion Tcav gL h₁) + volume U ≤ volume (fluidRegion Tcav gL h₂) := by
      rw [← measure_union hdisj hU_meas]
      exact measure_mono hsub
    have hU_real_pos : 0 < volume.real U := ENNReal.toReal_pos hU_pos.ne' hfinU
    have hreal_le :
        fluidRegionVol Tcav gL h₁ + volume.real U ≤ fluidRegionVol Tcav gL h₂ := by
      rw [fluidRegionVol, fluidRegionVol, measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add hfin₁ hfinU]
      exact ENNReal.toReal_mono hfin₂ hadd_le
    linarith
  exact ⟨hlt, hmin_vol, hmax_vol, hstrict⟩

/-- Existence and uniqueness of the hydrostatic fill height $h^* \in [h_{\min}, h_{\max}]$
for an open, connected, bounded tank cavity $\mathcal{T}$, attitude $R_L \in \mathrm{SO}(3)$,
and fill fraction $\sigma \in [0, 1]$ (Section III-B, Eq. (30)). -/
theorem existsUnique_fluidRegionVol_eq {Tcav : Set (EuclideanSpace ℝ (Fin 3))}
    (hopen : IsOpen Tcav) (hconn : IsConnected Tcav) (hbdd : Bornology.IsBounded Tcav)
    {RL : Matrix (Fin 3) (Fin 3) ℝ} (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {σ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) :
    let gL := bodyGravityDirVec3 RL
    let S := (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪gL, x⟫) '' Tcav
    ∃! hstar : ℝ,
      hstar ∈ Set.Icc (sInf S) (sSup S) ∧
        fluidRegionVol Tcav gL hstar = fluidVolume σ (volume.real Tcav) := by
  intro gL S
  have hgL : gL ≠ 0 := bodyGravityDirVec3_ne_zero hRL
  have hfin : volume Tcav ≠ ⊤ := hbdd.measure_lt_top.ne
  have hcont : Continuous (fluidRegionVol Tcav gL) :=
    continuous_fluidRegionVol hopen.measurableSet hfin hgL
  obtain ⟨hlt, hmin_vol, hmax_vol, hstrict⟩ :=
    strictMonoOn_fluidRegionVol_of_isOpen_isConnected hopen hconn hbdd hgL
  have hVT_nonneg : 0 ≤ volume.real Tcav := measureReal_nonneg
  have htarget :
      fluidVolume σ (volume.real Tcav) ∈
        Set.Icc (fluidRegionVol Tcav gL (sInf S)) (fluidRegionVol Tcav gL (sSup S)) := by
    rw [hmin_vol, hmax_vol, fluidVolume_def]
    exact ⟨mul_nonneg hσ.1 hVT_nonneg, mul_le_of_le_one_left hVT_nonneg hσ.2⟩
  obtain ⟨hstar, hmem, heq⟩ := intermediate_value_Icc hlt.le hcont.continuousOn htarget
  exact ⟨hstar, ⟨hmem, heq⟩, fun _ ⟨h'mem, h'eq⟩ ↦
    hstrict.injOn h'mem hmem (h'eq.trans heq.symm)⟩

/-- For strictly partial fill $\sigma \in (0, 1)$, the hydrostatic fill height $h^*$ is unique
on all of $\mathbb{R}$ (Section III-B, Eq. (30)). -/
theorem existsUnique_fluidRegionVol_eq_open {Tcav : Set (EuclideanSpace ℝ (Fin 3))}
    (hopen : IsOpen Tcav) (hconn : IsConnected Tcav) (hbdd : Bornology.IsBounded Tcav)
    {RL : Matrix (Fin 3) (Fin 3) ℝ} (hRL : RL ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo (0 : ℝ) 1) :
    ∃! hstar : ℝ,
      fluidRegionVol Tcav (bodyGravityDirVec3 RL) hstar = fluidVolume σ (volume.real Tcav) := by
  let gL := bodyGravityDirVec3 RL
  let S := (fun x : EuclideanSpace ℝ (Fin 3) ↦ ⟪gL, x⟫) '' Tcav
  have hgL : gL ≠ 0 := bodyGravityDirVec3_ne_zero hRL
  have hfin : volume Tcav ≠ ⊤ := hbdd.measure_lt_top.ne
  have hmono : Monotone (fluidRegionVol Tcav gL) := monotone_fluidRegionVol hfin gL
  obtain ⟨_, hmin_vol, hmax_vol, _⟩ :=
    strictMonoOn_fluidRegionVol_of_isOpen_isConnected hopen hconn hbdd hgL
  have hVT_pos : 0 < volume.real Tcav :=
    ENNReal.toReal_pos (hopen.measure_pos volume hconn.nonempty).ne' hfin
  have hVF_pos : 0 < fluidVolume σ (volume.real Tcav) := by
    rw [fluidVolume_def]
    exact mul_pos hσ.1 hVT_pos
  have hVF_lt : fluidVolume σ (volume.real Tcav) < volume.real Tcav := by
    rw [fluidVolume_def]
    nlinarith [hσ.2]
  obtain ⟨hstar, ⟨_, heq⟩, huniq⟩ :=
    existsUnique_fluidRegionVol_eq hopen hconn hbdd hRL ⟨hσ.1.le, hσ.2.le⟩
  refine ⟨hstar, heq, fun h hh ↦ huniq h ⟨?_, hh⟩⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hle : fluidRegionVol Tcav gL h ≤ fluidRegionVol Tcav gL (sInf S) := hmono hlt.le
    rw [hh, hmin_vol] at hle
    linarith
  · by_contra hgt
    push Not at hgt
    have hle : fluidRegionVol Tcav gL (sSup S) ≤ fluidRegionVol Tcav gL h := hmono hgt.le
    rw [hh, hmax_vol] at hle
    linarith

/-! ## 3. Continuous Moment of Inertia Tensor and Parallel-Axis Theorem -/

/-- Combined center of mass $\mathcal{O}_{\mathrm{cm}}$ of the tank and fluid (Section III-B). -/
def combinedCenterOfMass (mT mHat VT VF : ℝ)
    (Tcav Freg : Set (EuclideanSpace ℝ (Fin 3))) : EuclideanSpace ℝ (Fin 3) :=
  (mT / (mHat * VT)) • Dynamics.setFirstMoment 1 Tcav +
    ((mHat - mT) / (mHat * VF)) • Dynamics.setFirstMoment 1 Freg

theorem combinedCenterOfMass_def (mT mHat VT VF : ℝ)
    (Tcav Freg : Set (EuclideanSpace ℝ (Fin 3))) :
    combinedCenterOfMass mT mHat VT VF Tcav Freg =
      (mT / (mHat * VT)) • Dynamics.setFirstMoment 1 Tcav +
        ((mHat - mT) / (mHat * VF)) • Dynamics.setFirstMoment 1 Freg := by rfl

/-- Expression of `combinedCenterOfMass` in terms of `Dynamics.setCOM`. -/
theorem combinedCenterOfMass_eq_setCOM {mT mHat VT VF : ℝ} (hVT : VT ≠ 0) (hVF : VF ≠ 0)
    {Tcav Freg : Set (EuclideanSpace ℝ (Fin 3))}
    (hvolT : volume.real Tcav = VT) (hvolF : volume.real Freg = VF) :
    combinedCenterOfMass mT mHat VT VF Tcav Freg =
      mHat⁻¹ • (mT • Dynamics.setCOM Tcav + (mHat - mT) • Dynamics.setCOM Freg) := by
  have hT_vol_ne : volume.real Tcav ≠ 0 := by simpa [hvolT] using hVT
  have hF_vol_ne : volume.real Freg ≠ 0 := by simpa [hvolF] using hVF
  have hT_first : Dynamics.setFirstMoment 1 Tcav = VT • Dynamics.setCOM Tcav := by
    rw [← Dynamics.setMass_smul_setCOM 1 hT_vol_ne, Dynamics.setMass_def, one_mul, hvolT]
  have hF_first : Dynamics.setFirstMoment 1 Freg = VF • Dynamics.setCOM Freg := by
    rw [← Dynamics.setMass_smul_setCOM 1 hF_vol_ne, Dynamics.setMass_def, one_mul, hvolF]
  rw [combinedCenterOfMass_def, hT_first, hF_first, smul_smul, smul_smul, smul_add, smul_smul,
    smul_smul]
  have hcT : (mT / (mHat * VT)) * VT = mHat⁻¹ * mT := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hVT, mul_one, mul_comm]
  have hcF : ((mHat - mT) / (mHat * VF)) * VF = mHat⁻¹ * (mHat - mT) := by
    rw [div_eq_mul_inv, mul_inv, mul_assoc, mul_assoc, inv_mul_cancel₀ hVF, mul_one, mul_comm]
  rw [hcT, hcF]

/-- Positive semidefiniteness of the continuous hydrostatic fluid inertia tensor
`Dynamics.setInertiaTensor ρ (fluidRegion Tcav gL h)` for nonnegative density and bounded
cavity. -/
theorem posSemidef_fluidRegion_inertiaTensor {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Tcav : Set (EuclideanSpace ℝ (Fin 3))} (hbdd : Bornology.IsBounded Tcav)
    (gL : EuclideanSpace ℝ (Fin 3)) (h : ℝ) :
    (Dynamics.setInertiaTensor ρ (fluidRegion Tcav gL h)).PosSemidef := by
  rw [Dynamics.setInertiaTensor_def]
  exact Dynamics.setInertiaTensorAbout_posSemidef_of_isBounded hρ
    (hbdd.subset Set.inter_subset_left) 0

/-- Continuous measure-theoretic parallel-axis theorem for the combined tank–fluid load
(Section III-B), derived from `Dynamics.setInertiaTensor_steiner`,
`Dynamics.setInertiaTensorAbout_steiner`, and `Dynamics.composite_steiner`. -/
theorem parallelAxis_combinedLoadInertia {mT mHat ρ VT VF : ℝ}
    (hmHat : mHat ≠ 0) (hVT : VT ≠ 0) (hVF : VF ≠ 0) (hmass : mHat - mT = ρ * VF)
    {Tcav Freg : Set (EuclideanSpace ℝ (Fin 3))}
    (hTcav_fin : volume Tcav ≠ ⊤) (hFreg_fin : volume Freg ≠ ⊤)
    (hTcav_int : IntegrableOn (fun x ↦ ‖x‖ ^ 2) Tcav)
    (hFreg_int : IntegrableOn (fun x ↦ ‖x‖ ^ 2) Freg)
    (hvolT : volume.real Tcav = VT) (hvolF : volume.real Freg = VF) :
    let Ocm := combinedCenterOfMass mT mHat VT VF Tcav Freg
    Dynamics.setInertiaTensorAbout (mT / VT) Tcav Ocm +
        Dynamics.setInertiaTensorAbout ρ Freg Ocm =
      Dynamics.setInertiaTensor (mT / VT) Tcav + Dynamics.setInertiaTensor ρ Freg -
        Dynamics.pointInertiaMatrix mHat Ocm.ofLp := by
  intro Ocm
  have hT_vol_ne : volume.real Tcav ≠ 0 := by simpa [hvolT] using hVT
  have hF_vol_ne : volume.real Freg ≠ 0 := by simpa [hvolF] using hVF
  have hm_T : Dynamics.setMass (mT / VT) Tcav = mT := by
    rw [Dynamics.setMass_def, hvolT, div_mul_cancel₀ mT hVT]
  have hm_F : Dynamics.setMass ρ Freg = ρ * VF := by
    rw [Dynamics.setMass_def, hvolF]
  have hT_origin := Dynamics.setInertiaTensor_steiner (mT / VT) hTcav_fin hTcav_int hT_vol_ne
  have hF_origin := Dynamics.setInertiaTensor_steiner ρ hFreg_fin hFreg_int hF_vol_ne
  have hT_about :=
    Dynamics.setInertiaTensorAbout_steiner (mT / VT) hTcav_fin hTcav_int hT_vol_ne Ocm
  have hF_about := Dynamics.setInertiaTensorAbout_steiner ρ hFreg_fin hFreg_int hF_vol_ne Ocm
  rw [hm_T] at hT_origin hT_about
  rw [hm_F] at hF_origin hF_about
  let m : Fin 2 → ℝ := ![mT, ρ * VF]
  let c : Fin 2 → Fin 3 → ℝ := ![(Dynamics.setCOM Tcav).ofLp, (Dynamics.setCOM Freg).ofLp]
  let I_local : Fin 2 → Matrix (Fin 3) (Fin 3) ℝ :=
    ![Dynamics.setInertiaTensorAbout (mT / VT) Tcav (Dynamics.setCOM Tcav),
      Dynamics.setInertiaTensorAbout ρ Freg (Dynamics.setCOM Freg)]
  have hM : ∑ i : Fin 2, m i = mHat := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, m, ← hmass]
    ring
  have hM_ne : ∑ i : Fin 2, m i ≠ 0 := hM ▸ hmHat
  have hc_tot : ((∑ i : Fin 2, m i)⁻¹ • ∑ i : Fin 2, m i • c i) = Ocm.ofLp := by
    have hOcm := combinedCenterOfMass_eq_setCOM (mT := mT) (mHat := mHat) hVT hVF hvolT hvolF
    rw [hM]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, m, c]
    simpa [Ocm, hmass] using congrArg WithLp.ofLp hOcm.symm
  have hcomp := Dynamics.composite_steiner m c I_local 0 hM_ne
  dsimp only at hcomp
  rw [hc_tot, hM] at hcomp
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, m, c,
    I_local] at hcomp
  have hLHS :
      (Dynamics.setInertiaTensorAbout (mT / VT) Tcav (Dynamics.setCOM Tcav) +
          Dynamics.pointInertiaMatrix mT (Dynamics.setCOM Tcav).ofLp) +
        (Dynamics.setInertiaTensorAbout ρ Freg (Dynamics.setCOM Freg) +
          Dynamics.pointInertiaMatrix (ρ * VF) (Dynamics.setCOM Freg).ofLp) =
        Dynamics.setInertiaTensor (mT / VT) Tcav + Dynamics.setInertiaTensor ρ Freg := by
    rw [← hT_origin, ← hF_origin]
  have hsubT : (Dynamics.setCOM Tcav).ofLp - Ocm.ofLp = (Dynamics.setCOM Tcav - Ocm).ofLp := rfl
  have hsubF : (Dynamics.setCOM Freg).ofLp - Ocm.ofLp = (Dynamics.setCOM Freg - Ocm).ofLp := rfl
  have hRHS :
      (Dynamics.setInertiaTensorAbout (mT / VT) Tcav (Dynamics.setCOM Tcav) +
          Dynamics.pointInertiaMatrix mT ((Dynamics.setCOM Tcav).ofLp - Ocm.ofLp)) +
        (Dynamics.setInertiaTensorAbout ρ Freg (Dynamics.setCOM Freg) +
          Dynamics.pointInertiaMatrix (ρ * VF) ((Dynamics.setCOM Freg).ofLp - Ocm.ofLp)) =
        Dynamics.setInertiaTensorAbout (mT / VT) Tcav Ocm +
          Dynamics.setInertiaTensorAbout ρ Freg Ocm := by
    rw [hsubT, hsubF, ← hT_about, ← hF_about]
  rw [hLHS, hRHS] at hcomp
  exact eq_sub_iff_add_eq.mpr hcomp.symm

end Papers.arxiv_2602_24260

end

end
