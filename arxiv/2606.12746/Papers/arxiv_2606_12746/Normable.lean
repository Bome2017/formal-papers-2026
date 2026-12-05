module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Constructive Notes
   on Locally Convex Spaces", arXiv:2606.12746, https://arxiv.org/abs/2606.12746. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_12746.Topology

/-!
# Normability of Linear Functionals and Locatedness of Kernels

Formalizes the Section 2 normability and kernel-locatedness theory from Douglas S. Bridges,
*Constructive Notes on Locally Convex Spaces* (`arXiv:2606.12746`).

## Main declarations

- **Scale-inclusion set and Lemma `l32`**: `LocallyConvex.scaleSet`,
  `LocallyConvex.pos_fDist_ker_set_eq_scaleSet`,
  `LocallyConvex.isFLocated_ker_iff_exists_isGLB_scaleSet`,
  `LocallyConvex.scaleSet_glb_pos`, `LocallyConvex.ker_isFLocated_and_scaleSet_pos`.
- **`F`-normability and `F`-norm identities**: `LocallyConvex.fNorm`,
  `LocallyConvex.IsFNormed`, `LocallyConvex.IsNormed`, `LocallyConvex.fNorm_eq_sSup_unitSphere`,
  `LocallyConvex.norm_le_fNorm_mul_sum`, `LocallyConvex.fNorm_le_of_bound`,
  `LocallyConvex.fNorm_eq_sInf_bounds`.
- **Proposition `p33`**: `LocallyConvex.isFNormed_iff_isFLocated_ker`,
  `LocallyConvex.fDist_ker_eq_norm_div_fNorm`, `LocallyConvex.fNorm_eq_inv_sInf_scaleSet`,
  and `LocallyConvex.exists_isFNormed_isFLocated_ker`.

## Source correspondence

- `locally_convex_spaces_110626.tex`, Section 2:
  - Lemma `\ref{l32}` (lines 328–372): `LocallyConvex.ker_isFLocated_and_scaleSet_pos`,
    `LocallyConvex.isFLocated_ker_iff_exists_isGLB_scaleSet`, and `LocallyConvex.scaleSet_glb_pos`
    (omitting the classically redundant hypothesis `u ≠ 0`).
  - Equation `(zz1)` and norm inequalities (lines 382–412): `LocallyConvex.fNorm`,
    `LocallyConvex.IsFNormed`, `LocallyConvex.IsNormed`, `LocallyConvex.fNorm_eq_sSup_unitSphere`,
    `LocallyConvex.norm_le_fNorm_mul_sum`, `LocallyConvex.fNorm_le_of_bound`, and
    `LocallyConvex.fNorm_eq_sInf_bounds`.
  - Proposition `\ref{p33}` (lines 419–475): `LocallyConvex.isFNormed_iff_isFLocated_ker`,
    `LocallyConvex.fDist_ker_eq_norm_div_fNorm`, and `LocallyConvex.fNorm_eq_inv_sInf_scaleSet`.
-/

@[expose] public section

open Set
open scoped Pointwise

namespace Papers.arxiv_2606_12746.LocallyConvex

section ScaleAndFNormDefs

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- The set `{ t > 0 | u x ∈ t • u '' closedFBall p F 0 1 }` used to test `F`-locatedness
of `ker u`. -/
def scaleSet (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) (x : X) : Set ℝ :=
  { t : ℝ | 0 < t ∧ u x ∈ (t : 𝕜) • (u '' closedFBall p F 0 1) }

/-- Definitional unfolding of `LocallyConvex.scaleSet`. -/
theorem scaleSet_def (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) (x : X) :
    scaleSet p F u x = { t : ℝ | 0 < t ∧ u x ∈ (t : 𝕜) • (u '' closedFBall p F 0 1) } := rfl

/-- Membership characterization for `LocallyConvex.scaleSet`. -/
@[simp, grind =]
theorem mem_scaleSet_iff (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) (x : X) (t : ℝ) :
    t ∈ scaleSet p F u x ↔ 0 < t ∧ ∃ z ∈ closedFBall p F 0 1, u x = (t : 𝕜) * u z := by
  rw [scaleSet_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ht, y, ⟨z, hz, rfl⟩, hy⟩
    exact ⟨ht, z, hz, by simpa [smul_eq_mul, eq_comm] using hy⟩
  · rintro ⟨ht, z, hz, hux⟩
    exact ⟨ht, u z, ⟨z, hz, rfl⟩, by simpa [smul_eq_mul, eq_comm] using hux⟩

/-- The `F`-norm `‖u‖_F = sup { ‖u x‖ | ∑ i ∈ F, p i x ≤ 1 }` of a linear functional. -/
noncomputable def fNorm (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) : ℝ :=
  sSup ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1)

/-- Definitional unfolding of `LocallyConvex.fNorm`. -/
theorem fNorm_def (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) :
    fNorm p F u = sSup ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1) := rfl

/-- A linear functional `u` is `F`-normed if `{ ‖u x‖ | x ∈ closedFBall p F 0 1 }` has a least
upper bound. -/
def IsFNormed (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) : Prop :=
  ∃ M : ℝ, IsLUB ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1) M

/-- Definitional unfolding of `LocallyConvex.IsFNormed`. -/
theorem isFNormed_def (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) :
    IsFNormed p F u = ∃ M : ℝ, IsLUB ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1) M := rfl

/-- Characterization of `LocallyConvex.IsFNormed`. -/
@[simp, grind =]
theorem isFNormed_iff (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) :
    IsFNormed p F u ↔ IsLUB ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1) (fNorm p F u) := by
  refine ⟨fun ⟨M, hM⟩ ↦ ?_, fun h ↦ ⟨fNorm p F u, h⟩⟩
  have hne : ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1).Nonempty :=
    ⟨‖u 0‖, 0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
  rwa [fNorm_def, hM.csSup_eq hne]

/-- A linear functional `u` is normed if it is `F`-normed for every nonempty finite `F ⊆ ι`. -/
def IsNormed (u : X →ₗ[𝕜] 𝕜) : Prop :=
  ∀ F : Finset ι, F.Nonempty → IsFNormed p F u

/-- Definitional unfolding of `LocallyConvex.IsNormed`. -/
theorem isNormed_def (u : X →ₗ[𝕜] 𝕜) :
    IsNormed p u = ∀ F : Finset ι, F.Nonempty → IsFNormed p F u := rfl

/-- Characterization of `LocallyConvex.IsNormed`. -/
@[simp, grind =]
theorem isNormed_iff (u : X →ₗ[𝕜] 𝕜) :
    IsNormed p u ↔ ∀ F : Finset ι, F.Nonempty → IsFNormed p F u := Iff.rfl

end ScaleAndFNormDefs

section LemmaL32

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- Equivalence between the positive `F`-distance set to `ker u` and `scaleSet p F u x`. -/
theorem pos_fDist_ker_set_eq_scaleSet (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) (x : X) :
    { t : ℝ | 0 < t ∧ ∃ y ∈ (LinearMap.ker u : Set X), ∑ i ∈ F, p i (x - y) ≤ t } =
      scaleSet p F u x := by
  ext t
  rw [Set.mem_ofPred_eq, mem_scaleSet_iff]
  refine and_congr_right fun ht ↦ ⟨?_, ?_⟩
  · rintro ⟨y, hy, hsum⟩
    refine ⟨((t⁻¹ : ℝ) : 𝕜) • (x - y), ?_, ?_⟩
    · rw [mem_closedFBall_iff, sub_zero]
      calc ∑ i ∈ F, p i (((t⁻¹ : ℝ) : 𝕜) • (x - y))
          = ∑ i ∈ F, t⁻¹ * p i (x - y) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr ht)]
        _ = t⁻¹ * ∑ i ∈ F, p i (x - y) := (Finset.mul_sum ..).symm
        _ ≤ t⁻¹ * t := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr ht.le)
        _ = 1 := inv_mul_cancel₀ ht.ne'
    · rw [map_smul, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ ht.ne',
        RCLike.ofReal_one, one_mul, map_sub, LinearMap.mem_ker.mp hy, sub_zero]
  · rintro ⟨z, hz, hux⟩
    refine ⟨x - (t : 𝕜) • z, ?_, ?_⟩
    · rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, hux, sub_self]
    · rw [sub_sub_cancel]
      rw [mem_closedFBall_iff, sub_zero] at hz
      calc ∑ i ∈ F, p i ((t : 𝕜) • z)
          = ∑ i ∈ F, t * p i z := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos ht]
        _ = t * ∑ i ∈ F, p i z := (Finset.mul_sum ..).symm
        _ ≤ t * 1 := mul_le_mul_of_nonneg_left hz ht.le
        _ = t := mul_one t

private lemma lowerBounds_ker_dist_eq_lowerBounds_scaleSet (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) (x : X) :
    lowerBounds ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' (LinearMap.ker u : Set X)) =
      lowerBounds (scaleSet p F u x) := by
  rw [← pos_fDist_ker_set_eq_scaleSet p F u x]
  ext b
  constructor
  · intro hb t ⟨_, y, hy, hle⟩
    exact (hb ⟨y, hy, rfl⟩).trans hle
  · rintro hb _ ⟨y, hy, rfl⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hnonneg : 0 ≤ ∑ i ∈ F, p i (x - y) := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    exact hb ⟨by linarith, y, hy, by linarith⟩

/-- A real number `d` is a greatest lower bound of the `F`-distances from `x` to `ker u` if and
only if it is a greatest lower bound of `scaleSet p F u x`. -/
theorem isGLB_ker_dist_iff_isGLB_scaleSet (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) (x : X) (d : ℝ) :
    IsGLB ((fun y ↦ ∑ i ∈ F, p i (x - y)) '' (LinearMap.ker u : Set X)) d ↔
      IsGLB (scaleSet p F u x) d := by
  have hlb := lowerBounds_ker_dist_eq_lowerBounds_scaleSet p F u x
  simp only [IsGLB, IsGreatest, hlb]

/-- `ker u` is `F`-located if and only if `scaleSet p F u x` has a greatest lower bound for
every `x : X`. -/
theorem isFLocated_ker_iff_exists_isGLB_scaleSet (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) :
    IsFLocated p F (LinearMap.ker u : Set X) ↔ ∀ x : X, ∃ s : ℝ, IsGLB (scaleSet p F u x) s := by
  refine forall_congr' fun x ↦ exists_congr fun d ↦ ?_
  exact isGLB_ker_dist_iff_isGLB_scaleSet p F u x d

/-- When `‖u x‖ ≤ C * ∑ i ∈ F, p i x` with `C > 0` and `u x ≠ 0`, any greatest lower bound of
`scaleSet p F u x` is strictly positive. -/
theorem scaleSet_glb_pos {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) {x : X} (hux : u x ≠ 0)
    {s : ℝ} (hs : IsGLB (scaleSet p F u x) s) : 0 < s := by
  have hpos : 0 < ‖u x‖ / C := div_pos (norm_pos_iff.mpr hux) hC
  have hlb : ‖u x‖ / C ∈ lowerBounds (scaleSet p F u x) := by
    intro t ht
    rw [mem_scaleSet_iff] at ht
    rcases ht with ⟨ht, z, hz, huxz⟩
    rw [mem_closedFBall_iff, sub_zero] at hz
    have h1 : ‖u x‖ ≤ t * C := by
      calc ‖u x‖ = ‖(t : 𝕜) * u z‖ := by rw [huxz]
        _ = t * ‖u z‖ := by rw [norm_mul, RCLike.norm_ofReal, abs_of_pos ht]
        _ ≤ t * (C * ∑ i ∈ F, p i z) := mul_le_mul_of_nonneg_left (hbound z) ht.le
        _ ≤ t * (C * 1) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hC.le) ht.le
        _ = t * C := by ring
    exact (div_le_iff₀ hC).mpr h1
  exact hpos.trans_le (hs.2 hlb)

/-- Equivalence of `F`-locatedness of `ker u` with existence of `s_x = inf scaleSet p F u x`
and positivity of `s_x` whenever `u x ≠ 0`. -/
theorem ker_isFLocated_and_scaleSet_pos {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) :
    (IsFLocated p F (LinearMap.ker u : Set X) ↔ ∀ x : X, ∃ s : ℝ, IsGLB (scaleSet p F u x) s) ∧
      ∀ x : X, u x ≠ 0 → ∀ s : ℝ, IsGLB (scaleSet p F u x) s → 0 < s :=
  ⟨isFLocated_ker_iff_exists_isGLB_scaleSet p F u,
    fun _ hux _ hs ↦ scaleSet_glb_pos p hC hbound hux hs⟩

end LemmaL32

section FNormIdentities

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- The `F`-norm `fNorm p F u` is always nonnegative. -/
theorem fNorm_nonneg (F : Finset ι) (u : X →ₗ[𝕜] 𝕜) : 0 ≤ fNorm p F u := by
  rw [fNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ norm_nonneg _

/-- For an `F`-normed functional `u` and `x ∈ closedFBall p F 0 1`, `‖u x‖ ≤ fNorm p F u`. -/
theorem norm_le_fNorm_of_mem_closedFBall {F : Finset ι} {u : X →ₗ[𝕜] 𝕜}
    (hu : IsFNormed p F u) {x : X} (hx : x ∈ closedFBall p F 0 1) :
    ‖u x‖ ≤ fNorm p F u :=
  le_csSup ((isFNormed_iff p F u).mp hu).bddAbove ⟨x, hx, rfl⟩

/-- Any `F`-normed functional `u` satisfies `‖u x‖ ≤ fNorm p F u * ∑ i ∈ F, p i x` for all
`x : X`. -/
theorem norm_le_fNorm_mul_sum {F : Finset ι} {u : X →ₗ[𝕜] 𝕜}
    (hu : IsFNormed p F u) (x : X) :
    ‖u x‖ ≤ fNorm p F u * ∑ i ∈ F, p i x := by
  set s : ℝ := ∑ i ∈ F, p i x
  have hs_nonneg : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
  rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
  · have hmul : ∀ n : ℕ, ((n : ℝ) * ‖u x‖) ≤ fNorm p F u := by
      intro n
      have hmem : ((n : ℝ) : 𝕜) • x ∈ closedFBall p F 0 1 := by
        rw [mem_closedFBall_iff, sub_zero]
        have hsum : ∑ i ∈ F, p i (((n : ℝ) : 𝕜) • x) = (n : ℝ) * s := by
          calc ∑ i ∈ F, p i (((n : ℝ) : 𝕜) • x)
              = ∑ i ∈ F, (n : ℝ) * p i x := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]
            _ = (n : ℝ) * s := (Finset.mul_sum ..).symm
        rw [hsum, ← hs0, mul_zero]
        exact zero_le_one
      have hb := norm_le_fNorm_of_mem_closedFBall p hu hmem
      rwa [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)] at hb
    have hux0 : ‖u x‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖u x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      obtain ⟨n, hn⟩ := exists_nat_gt (fNorm p F u / ‖u x‖)
      have hn' : fNorm p F u < (n : ℝ) * ‖u x‖ := (div_lt_iff₀ hpos).mp hn
      exact hn'.not_ge (hmul n)
    rw [hux0, ← hs0, mul_zero]
  · have hmem : ((s⁻¹ : ℝ) : 𝕜) • x ∈ closedFBall p F 0 1 := by
      rw [mem_closedFBall_iff, sub_zero]
      calc ∑ i ∈ F, p i (((s⁻¹ : ℝ) : 𝕜) • x)
          = ∑ i ∈ F, s⁻¹ * p i x := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos)]
        _ = s⁻¹ * s := (Finset.mul_sum ..).symm
        _ = 1 := inv_mul_cancel₀ hs_pos.ne'
        _ ≤ 1 := le_rfl
    have hb := norm_le_fNorm_of_mem_closedFBall p hu hmem
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos)] at hb
    calc ‖u x‖ = s * (s⁻¹ * ‖u x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
      _ ≤ s * fNorm p F u := mul_le_mul_of_nonneg_left hb hs_pos.le
      _ = fNorm p F u * s := mul_comm _ _

/-- A linear functional `u` satisfying `‖u x‖ ≤ C * ∑ i ∈ F, p i x` for `C ≥ 0` is
`F`-normed. -/
theorem isFNormed_of_bound {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) : IsFNormed p F u := by
  have hne : ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1).Nonempty :=
    ⟨‖u 0‖, 0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
  have hbdd : BddAbove ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedFBall_iff, sub_zero] at hx
    calc ‖u x‖ ≤ C * ∑ i ∈ F, p i x := hbound x
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hx hC
      _ = C := mul_one C
  exact ⟨_, isLUB_csSup hne hbdd⟩

/-- Any constant `C ≥ 0` bounding `‖u x‖ ≤ C * ∑ i ∈ F, p i x` satisfies `fNorm p F u ≤ C`. -/
theorem fNorm_le_of_bound {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) : fNorm p F u ≤ C := by
  rw [fNorm_def]
  have hne : ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1).Nonempty :=
    ⟨‖u 0‖, 0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_closedFBall_iff, sub_zero] at hx
  calc ‖u x‖ ≤ C * ∑ i ∈ F, p i x := hbound x
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hx hC
    _ = C := mul_one C

/-- For an `F`-normed functional `u`, `fNorm p F u` is the greatest lower bound of all positive
constants `C` satisfying `∀ x, ‖u x‖ ≤ C * ∑ i ∈ F, p i x`. -/
theorem fNorm_eq_sInf_bounds {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} (hu : IsFNormed p F u) :
    IsGLB { C : ℝ | 0 < C ∧ ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x } (fNorm p F u) := by
  refine ⟨?_, ?_⟩
  · intro C hC
    exact fNorm_le_of_bound p hC.1.le hC.2
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    refine hb ⟨add_pos_of_nonneg_of_pos (fNorm_nonneg p F u) hε, fun x ↦ ?_⟩
    have hsum_nonneg : 0 ≤ ∑ i ∈ F, p i x := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    calc ‖u x‖ ≤ fNorm p F u * ∑ i ∈ F, p i x := norm_le_fNorm_mul_sum p hu x
      _ ≤ (fNorm p F u + ε) * ∑ i ∈ F, p i x :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hsum_nonneg

/-- When the unit `F`-sphere `{ x | ∑ i ∈ F, p i x = 1 }` is nonempty, the `F`-norm of an
`F`-normed functional equals the supremum of `‖u x‖` over that sphere. -/
theorem fNorm_eq_sSup_unitSphere {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} (hu : IsFNormed p F u)
    (hne : ({ x : X | ∑ i ∈ F, p i x = 1 }).Nonempty) :
    fNorm p F u = sSup ((fun x ↦ ‖u x‖) '' { x : X | ∑ i ∈ F, p i x = 1 }) := by
  have hsub : { x : X | ∑ i ∈ F, p i x = 1 } ⊆ closedFBall p F 0 1 := by
    intro x hx
    rw [mem_closedFBall_iff, sub_zero]
    exact hx.le
  have hne_im : ((fun x ↦ ‖u x‖) '' { x : X | ∑ i ∈ F, p i x = 1 }).Nonempty := hne.image _
  have hbdd_im : BddAbove ((fun x ↦ ‖u x‖) '' { x : X | ∑ i ∈ F, p i x = 1 }) :=
    ((isFNormed_iff p F u).mp hu).bddAbove.mono (Set.image_mono hsub)
  refine le_antisymm ?_ ?_
  · have hne0 : ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1).Nonempty :=
      ⟨‖u 0‖, 0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
    rw [fNorm_def]
    refine csSup_le hne0 ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_closedFBall_iff, sub_zero] at hx
    set M₁ : ℝ := sSup ((fun x ↦ ‖u x‖) '' { x : X | ∑ i ∈ F, p i x = 1 })
    have hM₁_nonneg : 0 ≤ M₁ := Real.sSup_nonneg fun _ ⟨_, _, hz⟩ ↦ hz ▸ norm_nonneg _
    have hs_nonneg : 0 ≤ ∑ i ∈ F, p i x := Finset.sum_nonneg fun _ _ ↦ apply_nonneg _ _
    rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
    · have hmul : ∀ n : ℕ, ((n : ℝ) * ‖u x‖) ≤ fNorm p F u := by
        intro n
        have hmem : ((n : ℝ) : 𝕜) • x ∈ closedFBall p F 0 1 := by
          rw [mem_closedFBall_iff, sub_zero]
          have hsum : ∑ i ∈ F, p i (((n : ℝ) : 𝕜) • x) = (n : ℝ) * ∑ i ∈ F, p i x := by
            calc ∑ i ∈ F, p i (((n : ℝ) : 𝕜) • x)
                = ∑ i ∈ F, (n : ℝ) * p i x := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)]
              _ = (n : ℝ) * ∑ i ∈ F, p i x := (Finset.mul_sum ..).symm
          rw [hsum, ← hs0, mul_zero]
          exact zero_le_one
        have hb := norm_le_fNorm_of_mem_closedFBall p hu hmem
        rwa [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Nat.cast_nonneg n)] at hb
      have hux0 : ‖u x‖ = 0 := by
        by_contra hne_u
        have hpos : 0 < ‖u x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne_u)
        obtain ⟨n, hn⟩ := exists_nat_gt (fNorm p F u / ‖u x‖)
        have hn' : fNorm p F u < (n : ℝ) * ‖u x‖ := (div_lt_iff₀ hpos).mp hn
        exact hn'.not_ge (hmul n)
      dsimp only
      rw [hux0]
      exact hM₁_nonneg
    · set s : ℝ := ∑ i ∈ F, p i x
      set y : X := ((s⁻¹ : ℝ) : 𝕜) • x
      have hy_sphere : ∑ i ∈ F, p i y = 1 := by
        calc ∑ i ∈ F, p i y
            = ∑ i ∈ F, s⁻¹ * p i x := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos)]
          _ = s⁻¹ * s := (Finset.mul_sum ..).symm
          _ = 1 := inv_mul_cancel₀ hs_pos.ne'
      have hy_le : ‖u y‖ ≤ M₁ := le_csSup hbdd_im ⟨y, hy_sphere, rfl⟩
      rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hs_pos)] at hy_le
      calc ‖u x‖ = s * (s⁻¹ * ‖u x‖) := by rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul]
        _ ≤ s * M₁ := mul_le_mul_of_nonneg_left hy_le hs_pos.le
        _ ≤ 1 * M₁ := mul_le_mul_of_nonneg_right hx hM₁_nonneg
        _ = M₁ := one_mul M₁
  · exact csSup_le hne_im fun _ ⟨x, hx_s, hx_eq⟩ ↦
      hx_eq ▸ norm_le_fNorm_of_mem_closedFBall p hu (hsub hx_s)

end FNormIdentities

section PropositionP33

variable {𝕜 X ι : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
variable (p : SeminormFamily 𝕜 X ι)

/-- A nonzero linear functional satisfying `‖u x‖ ≤ C * ∑ i ∈ F, p i x` with `C > 0` has
strictly positive `F`-norm. -/
theorem fNorm_pos_of_ne_zero {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) (hu_ne : u ≠ 0) :
    0 < fNorm p F u := by
  obtain ⟨x₀, hx₀⟩ := DFunLike.ne_iff.mp hu_ne
  have hsum_pos : 0 < ∑ i ∈ F, p i x₀ := by
    by_contra hle
    push Not at hle
    have hsum0 : ∑ i ∈ F, p i x₀ ≤ 0 := hle
    have hnorm := (hbound x₀).trans (mul_nonpos_of_nonneg_of_nonpos hC.le hsum0)
    exact hx₀ (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
  set s : ℝ := ∑ i ∈ F, p i x₀
  set y : X := ((s⁻¹ : ℝ) : 𝕜) • x₀
  have hy : y ∈ closedFBall p F 0 1 := by
    rw [mem_closedFBall_iff, sub_zero]
    calc ∑ i ∈ F, p i y
        = ∑ i ∈ F, s⁻¹ * p i x₀ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hsum_pos)]
      _ = s⁻¹ * s := (Finset.mul_sum ..).symm
      _ = 1 := inv_mul_cancel₀ hsum_pos.ne'
      _ ≤ 1 := le_rfl
  have hy_pos : 0 < ‖u y‖ := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hsum_pos)]
    exact mul_pos (inv_pos.mpr hsum_pos) (norm_pos_iff.mpr hx₀)
  have hu_normed := isFNormed_of_bound p hC.le hbound
  exact hy_pos.trans_le (norm_le_fNorm_of_mem_closedFBall p hu_normed hy)

/-- For a nonzero linear functional bounded by `C * ∑ i ∈ F, p i ·` with `C > 0`, the
`F`-distance from `a` to `ker u` equals `‖u a‖ / fNorm p F u`. -/
theorem fDist_ker_eq_norm_div_fNorm {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) (hu_ne : u ≠ 0) (a : X) :
    fDist p F a (LinearMap.ker u : Set X) = ‖u a‖ / fNorm p F u := by
  have hu_normed : IsFNormed p F u := isFNormed_of_bound p hC.le hbound
  have hfN_pos : 0 < fNorm p F u := fNorm_pos_of_ne_zero p hC hbound hu_ne
  have hker_ne : (LinearMap.ker u : Set X).Nonempty := ⟨0, by simp⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt : fNorm p F u / (1 + ε * fNorm p F u / (‖u a‖ + 1)) < fNorm p F u := by
      have hden_gt : 1 < 1 + ε * fNorm p F u / (‖u a‖ + 1) := by
        have : 0 < ε * fNorm p F u / (‖u a‖ + 1) := by positivity
        linarith
      exact div_lt_self hfN_pos hden_gt
    set M := fNorm p F u / (1 + ε * fNorm p F u / (‖u a‖ + 1))
    have hM_pos : 0 < M := by positivity
    have hne : ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1).Nonempty :=
      ⟨‖u 0‖, 0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
    obtain ⟨_, ⟨x, hx, rfl⟩, hx_gt⟩ := (lt_csSup_iff ((isFNormed_iff p F u).mp hu_normed).bddAbove
      hne).mp (by rw [← fNorm_def]; exact hlt)
    have hux_ne : u x ≠ 0 := norm_pos_iff.mp (hM_pos.trans hx_gt)
    set z : X := a - (u a / u x) • x
    have hz_ker : z ∈ (LinearMap.ker u : Set X) := by
      rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul,
        div_mul_cancel₀ _ hux_ne, sub_self]
    rw [mem_closedFBall_iff, sub_zero] at hx
    calc fDist p F a (LinearMap.ker u : Set X)
        ≤ ∑ i ∈ F, p i (a - z) := fDist_le_of_mem p hz_ker
      _ = ∑ i ∈ F, p i ((u a / u x) • x) := by simp [z]
      _ = (‖u a‖ / ‖u x‖) * ∑ i ∈ F, p i x := by
          calc ∑ i ∈ F, p i ((u a / u x) • x)
              = ∑ i ∈ F, (‖u a‖ / ‖u x‖) * p i x := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [map_smul_eq_mul, norm_div]
            _ = (‖u a‖ / ‖u x‖) * ∑ i ∈ F, p i x := (Finset.mul_sum ..).symm
      _ ≤ (‖u a‖ / ‖u x‖) * 1 := mul_le_mul_of_nonneg_left hx (by positivity)
      _ = ‖u a‖ / ‖u x‖ := mul_one _
      _ ≤ ‖u a‖ / M := by gcongr
      _ = ‖u a‖ / fNorm p F u * (1 + ε * fNorm p F u / (‖u a‖ + 1)) := by
          dsimp [M]
          rw [div_div_eq_mul_div]
          ring
      _ = ‖u a‖ / fNorm p F u + ε * (‖u a‖ / (‖u a‖ + 1)) := by
          field_simp [hfN_pos.ne']
      _ ≤ ‖u a‖ / fNorm p F u + ε * 1 := by
          gcongr
          rw [div_le_one (by positivity)]
          linarith [norm_nonneg (u a)]
      _ = ‖u a‖ / fNorm p F u + ε := by rw [mul_one]
  · rw [fDist_def]
    refine le_csInf (hker_ne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hy
    have h1 : ‖u a‖ ≤ fNorm p F u * ∑ i ∈ F, p i (a - y) := by
      have hsub : u (a - y) = u a := by simp [hy]
      rw [← hsub]
      exact norm_le_fNorm_mul_sum p hu_normed (a - y)
    exact (div_le_iff₀ hfN_pos).mpr (by simpa [mul_comm] using h1)

/-- When `‖u x‖ ≤ C * ∑ i ∈ F, p i x` with `C > 0` and `u x₀ = 1`, `sInf (scaleSet p F u x₀)` is
strictly positive and its reciprocal equals `fNorm p F u`. -/
theorem fNorm_eq_inv_sInf_scaleSet {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) {x₀ : X} (hx₀ : u x₀ = 1) :
    0 < sInf (scaleSet p F u x₀) ∧ fNorm p F u = (sInf (scaleSet p F u x₀))⁻¹ := by
  have hloc : IsFLocated p F (LinearMap.ker u : Set X) :=
    (isFLocated_iff_nonempty p).mpr ⟨0, by simp⟩
  obtain ⟨s, hs⟩ := (isFLocated_ker_iff_exists_isGLB_scaleSet p F u).mp hloc x₀
  have hs_ne : (scaleSet p F u x₀).Nonempty := by
    have h0 : u x₀ ≠ 0 := by rw [hx₀]; exact one_ne_zero
    have hsum_pos : 0 < ∑ i ∈ F, p i x₀ := by
      by_contra hle
      push Not at hle
      have hnorm := (hbound x₀).trans (mul_nonpos_of_nonneg_of_nonpos hC.le hle)
      exact h0 (norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _)))
    set S₀ : ℝ := ∑ i ∈ F, p i x₀
    refine ⟨S₀, (mem_scaleSet_iff ..).mpr ⟨hsum_pos, ?_⟩⟩
    refine ⟨((S₀⁻¹ : ℝ) : 𝕜) • x₀, ?_, ?_⟩
    · rw [mem_closedFBall_iff, sub_zero]
      calc ∑ i ∈ F, p i (((S₀⁻¹ : ℝ) : 𝕜) • x₀)
          = ∑ i ∈ F, S₀⁻¹ * p i x₀ := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hsum_pos)]
        _ = S₀⁻¹ * S₀ := (Finset.mul_sum ..).symm
        _ = 1 := inv_mul_cancel₀ hsum_pos.ne'
        _ ≤ 1 := le_rfl
    · rw [map_smul, smul_eq_mul, ← mul_assoc, ← RCLike.ofReal_mul, mul_inv_cancel₀ hsum_pos.ne',
        RCLike.ofReal_one, one_mul]
  have hs_eq : sInf (scaleSet p F u x₀) = s := hs.csInf_eq hs_ne
  rw [hs_eq]
  have hs_pos : 0 < s := scaleSet_glb_pos p hC hbound (by rw [hx₀]; exact one_ne_zero) hs
  refine ⟨hs_pos, ?_⟩
  have hne_ball : ((fun x ↦ ‖u x‖) '' closedFBall p F 0 1).Nonempty :=
    ⟨‖u 0‖, 0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
  rw [fNorm_def]
  refine IsLUB.csSup_eq ?_ hne_ball
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    dsimp only
    by_cases hux0 : u x = 0
    · rw [hux0, norm_zero]
      exact inv_nonneg.mpr hs_pos.le
    · set α : 𝕜 := ((‖u x‖ : ℝ) : 𝕜) / u x
      have hα_norm : ‖α‖ = 1 := by
        dsimp [α]
        rw [norm_div, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr hux0)]
      have hmem : α • x ∈ closedFBall p F 0 1 := by
        rw [mem_closedFBall_iff, sub_zero] at hx ⊢
        calc ∑ i ∈ F, p i (α • x) = ∑ i ∈ F, ‖α‖ * p i x := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul_eq_mul]
          _ = ∑ i ∈ F, p i x := by simp [hα_norm]
          _ ≤ 1 := hx
      have ht_mem : (‖u x‖)⁻¹ ∈ scaleSet p F u x₀ := by
        rw [mem_scaleSet_iff]
        refine ⟨inv_pos.mpr (norm_pos_iff.mpr hux0), α • x, hmem, ?_⟩
        calc u x₀ = 1 := hx₀
          _ = (((‖u x‖)⁻¹ : ℝ) : 𝕜) * ((‖u x‖ : ℝ) : 𝕜) := by
              rw [← RCLike.ofReal_mul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hux0),
                RCLike.ofReal_one]
          _ = (((‖u x‖)⁻¹ : ℝ) : 𝕜) * u (α • x) := by
              congr 1
              dsimp [α]
              rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hux0]
      exact (le_inv_comm₀ hs_pos (norm_pos_iff.mpr hux0)).mp (hs.1 ht_mem)
  · intro b hb
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    by_cases hε_ge : s⁻¹ ≤ ε
    · have hb0 : 0 ≤ b := by
        simpa using hb ⟨0, mem_closedFBall_self p F 0 zero_le_one, rfl⟩
      linarith
    · push Not at hε_ge
      have hpos_diff : 0 < s⁻¹ - ε := sub_pos.mpr hε_ge
      have hs_lt : s < (s⁻¹ - ε)⁻¹ := by
        calc s = (s⁻¹)⁻¹ := (inv_inv s).symm
          _ < (s⁻¹ - ε)⁻¹ := inv_strictAnti₀ hpos_diff (sub_lt_self s⁻¹ hε)
      obtain ⟨t, ht_mem, ht_lt⟩ := (csInf_lt_iff hs.bddBelow hs_ne).mp (hs_eq.symm ▸ hs_lt)
      rw [mem_scaleSet_iff] at ht_mem
      rcases ht_mem with ⟨ht_pos, z, hz, huxz⟩
      have h1_norm : 1 = t * ‖u z‖ := by
        have h := congrArg norm huxz
        simpa [hx₀, norm_mul, RCLike.norm_ofReal, abs_of_pos ht_pos] using h
      have huz_gt : s⁻¹ - ε < ‖u z‖ := by
        have hinv : ‖u z‖ = t⁻¹ := eq_inv_of_mul_eq_one_right (by linarith)
        rw [hinv]
        calc s⁻¹ - ε = ((s⁻¹ - ε)⁻¹)⁻¹ := (inv_inv _).symm
          _ < t⁻¹ := inv_strictAnti₀ ht_pos (hs_eq ▸ ht_lt)
      have huz_le_b : ‖u z‖ ≤ b := hb ⟨z, hz, rfl⟩
      linarith

/-- For a linear functional bounded by `C * ∑ i ∈ F, p i ·` with `C > 0`, `F`-normability
is equivalent to `F`-locatedness of `ker u`. -/
theorem isFNormed_iff_isFLocated_ker {F : Finset ι} {u : X →ₗ[𝕜] 𝕜} {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x : X, ‖u x‖ ≤ C * ∑ i ∈ F, p i x) :
    IsFNormed p F u ↔ IsFLocated p F (LinearMap.ker u : Set X) :=
  ⟨fun _ ↦ (isFLocated_iff_nonempty p).mpr ⟨0, by simp⟩,
    fun _ ↦ isFNormed_of_bound p hC.le hbound⟩

/-- Every continuous linear functional on a locally convex space is `F`-normed with `F`-located
kernel for some nonempty finite `F ⊆ ι`. -/
theorem exists_isFNormed_isFLocated_ker [TopologicalSpace X] [Nonempty ι]
    (hp : WithSeminorms p) (u : X →L[𝕜] 𝕜) :
    ∃ F : Finset ι, F.Nonempty ∧
      IsFNormed p F (u : X →ₗ[𝕜] 𝕜) ∧ IsFLocated p F (LinearMap.ker (u : X →ₗ[𝕜] 𝕜) : Set X) := by
  obtain ⟨C, hC, F, hF, hbound⟩ :=
    (linearFunctional_continuous_iff hp (u : X →ₗ[𝕜] 𝕜)).mp u.continuous
  have hnormed := isFNormed_of_bound p hC.le hbound
  exact ⟨F, hF, hnormed, (isFNormed_iff_isFLocated_ker p hC hbound).mp hnormed⟩

end PropositionP33

end Papers.arxiv_2606_12746.LocallyConvex
