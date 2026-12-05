module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nabh Singh, "Proof of the Finiteness of the
   Chromatic Number of Two-Dimensional Lacunary Distance Graphs", arXiv:2606.22539,
   https://arxiv.org/abs/2606.22539. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2606_22539.Defs

/-!
# Torus-Bin Colourings for Lonely Distance Sets

This module formalizes the geometric torus-bin colouring construction for lonely sets
$D \subseteq \mathbb{Z}^2$: any lonely distance set with gap $\delta > 0$ yields a finite proper
colouring of $G(\mathbb{Z}^2, D)$ using $(\lfloor 2/\delta \rfloor + 1)^2$ colours.

## Main declarations

- `Papers.arxiv_2606_22539.torusMap`: coordinate-wise torus map $\Phi_{\boldsymbol{\alpha}} :
  \mathbb{Z}^2 \to \mathbb{T}^2$.
- `Papers.arxiv_2606_22539.torusBinColor`: explicit partition of $[0, 1)^2$ into $M^2$
  half-open square bins.
- `Papers.arxiv_2606_22539.dist_torusMap_ge_of_adj`: adjacent vertices in $G(\mathbb{Z}^2, D)$
  are separated by at least $\delta / 2$ in the $\ell_\infty$ torus metric.
- `Papers.arxiv_2606_22539.torusBinColoring`: proper `(Fin M × Fin M)`-colouring of
  $G(\mathbb{Z}^2, D)$ whenever $1 / M < \delta / 2$.
- `Papers.arxiv_2606_22539.colorable_of_isLonelyWith`,
  `Papers.arxiv_2606_22539.chromaticNumber_le_of_isLonelyWith`: the chromatic number bound
  $\chi(G(\mathbb{Z}^2, D)) \le (\lfloor 2 / \delta \rfloor + 1)^2$.

## Source correspondence

- `main-paper.tex` (`arXiv:2606.22539`):
  - Section 2 (`torusMap`, `torusBinColor`, Lemma 1 `chromaticNumber_le_of_isLonelyWith`).

## Formalization Notes

None in Section 2.
-/

@[expose] public section

namespace Papers.arxiv_2606_22539

/-- Coordinate-wise torus map $\Phi_{\boldsymbol{\alpha}}(v) = (v_1 \alpha_1 \bmod 1,
v_2 \alpha_2 \bmod 1)$ from `ℤ × ℤ` into `UnitAddTorus (Fin 2)`. -/
noncomputable def torusMap (α : ℝ × ℝ) (v : ℤ × ℤ) : UnitAddTorus (Fin 2) :=
  fun i ↦ if i = 0 then (((v.1 : ℝ) * α.1 : ℝ) : UnitAddCircle)
    else (((v.2 : ℝ) * α.2 : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `torusMap`. -/
theorem torusMap_def (α : ℝ × ℝ) (v : ℤ × ℤ) :
    torusMap α v =
      (fun i : Fin 2 ↦ if i = 0 then (((v.1 : ℝ) * α.1 : ℝ) : UnitAddCircle)
        else (((v.2 : ℝ) * α.2 : ℝ) : UnitAddCircle)) := rfl

/-- Zero-th coordinate of `torusMap α v`. -/
@[simp, grind =]
theorem torusMap_apply_zero (α : ℝ × ℝ) (v : ℤ × ℤ) :
    torusMap α v 0 = (((v.1 : ℝ) * α.1 : ℝ) : UnitAddCircle) := rfl

/-- First coordinate of `torusMap α v`. -/
@[simp, grind =]
theorem torusMap_apply_one (α : ℝ × ℝ) (v : ℤ × ℤ) :
    torusMap α v 1 = (((v.2 : ℝ) * α.2 : ℝ) : UnitAddCircle) := rfl

private lemma dist_coe_unitAddCircle (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) = Real.distInt (x - y) := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, Real.distInt_def]

private lemma same_bin_dist_lt {M : ℕ} (hM : 0 < M) {x y : ℝ}
    (hbin : Nat.floor ((M : ℝ) * Int.fract x) = Nat.floor ((M : ℝ) * Int.fract y)) :
    Real.distInt (x - y) < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  let i : ℕ := Nat.floor ((M : ℝ) * Int.fract x)
  have hx0 : 0 ≤ (M : ℝ) * Int.fract x := mul_nonneg hM_pos.le (Int.fract_nonneg x)
  have hy0 : 0 ≤ (M : ℝ) * Int.fract y := mul_nonneg hM_pos.le (Int.fract_nonneg y)
  have hx_low : (i : ℝ) ≤ (M : ℝ) * Int.fract x := Nat.floor_le hx0
  have hx_high : (M : ℝ) * Int.fract x < (i : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy_low : (i : ℝ) ≤ (M : ℝ) * Int.fract y := by
    dsimp only [i]
    rw [hbin]
    exact Nat.floor_le hy0
  have hy_high : (M : ℝ) * Int.fract y < (i : ℝ) + 1 := by
    dsimp only [i]
    rw [hbin]
    exact Nat.lt_floor_add_one _
  have hdiff_abs : |(M : ℝ) * (Int.fract x - Int.fract y)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  have habs_lt : |Int.fract x - Int.fract y| < 1 / (M : ℝ) := by
    rw [abs_mul, abs_of_pos hM_pos] at hdiff_abs
    exact (lt_div_iff₀' hM_pos).mpr (by simpa [one_div] using hdiff_abs)
  have hxy_eq : x - y = (Int.fract x - Int.fract y) + ((⌊x⌋ - ⌊y⌋ : ℤ) : ℝ) := by
    have hx := Int.floor_add_fract x
    have hy := Int.floor_add_fract y
    push_cast
    linarith
  have hdist_le : Real.distInt (x - y) ≤ |Int.fract x - Int.fract y| := by
    rw [hxy_eq, Real.distInt_add_intCast]
    simpa using Real.distInt_le_abs_sub_int (Int.fract x - Int.fract y) 0
  exact hdist_le.trans_lt habs_lt

/-- Separation on `UnitAddTorus (Fin 2)` for adjacent vertices in `intDistanceGraph D`. -/
theorem dist_torusMap_ge_of_adj {D : Set (ℤ × ℤ)} {α : ℝ × ℝ} {δ : ℝ} (u v : ℤ × ℤ)
    (hα : ∀ d ∈ D, δ ≤ Real.distInt ((d.1 : ℝ) * α.1 + (d.2 : ℝ) * α.2))
    (hadj : (intDistanceGraph D).Adj u v) :
    δ / 2 ≤ dist (torusMap α u) (torusMap α v) := by
  have hmem : u - v ∈ D ∨ v - u ∈ D := (intDistanceGraph_adj.mp hadj).2
  have hdot : δ ≤ Real.distInt (((u.1 - v.1 : ℤ) : ℝ) * α.1 + ((u.2 - v.2 : ℤ) : ℝ) * α.2) := by
    rcases hmem with huv | hvu
    · exact hα (u - v) huv
    · have hneg := hα (v - u) hvu
      have heq : (((v - u).1 : ℝ) * α.1 + ((v - u).2 : ℝ) * α.2) =
          -(((u.1 - v.1 : ℤ) : ℝ) * α.1 + ((u.2 - v.2 : ℤ) : ℝ) * α.2) := by
        simp only [Prod.fst_sub, Prod.snd_sub]
        push_cast
        ring
      rwa [heq, Real.distInt_neg] at hneg
  have htri :
      Real.distInt (((u.1 - v.1 : ℤ) : ℝ) * α.1 + ((u.2 - v.2 : ℤ) : ℝ) * α.2) ≤
        Real.distInt (((u.1 - v.1 : ℤ) : ℝ) * α.1) +
          Real.distInt (((u.2 - v.2 : ℤ) : ℝ) * α.2) :=
    Real.distInt_add_le _ _
  have hc0 :
      Real.distInt (((u.1 - v.1 : ℤ) : ℝ) * α.1) = dist (torusMap α u 0) (torusMap α v 0) := by
    rw [torusMap_apply_zero, torusMap_apply_zero, dist_coe_unitAddCircle]
    push_cast
    ring_nf
  have hc1 :
      Real.distInt (((u.2 - v.2 : ℤ) : ℝ) * α.2) = dist (torusMap α u 1) (torusMap α v 1) := by
    rw [torusMap_apply_one, torusMap_apply_one, dist_coe_unitAddCircle]
    push_cast
    ring_nf
  have hle0 : dist (torusMap α u 0) (torusMap α v 0) ≤ dist (torusMap α u) (torusMap α v) :=
    dist_le_pi_dist _ _ 0
  have hle1 : dist (torusMap α u 1) (torusMap α v 1) ≤ dist (torusMap α u) (torusMap α v) :=
    dist_le_pi_dist _ _ 1
  linarith

/-- Square-bin colouring of `ℤ × ℤ` induced by partitioning $[0, 1)^2$ into $M^2$ half-open
sub-squares `[i / M, (i + 1) / M) × [j / M, (j + 1) / M)`. -/
noncomputable def torusBinColor (α : ℝ × ℝ) {M : ℕ} (hM : 0 < M) (v : ℤ × ℤ) :
    Fin M × Fin M :=
  (⟨Nat.floor ((M : ℝ) * Int.fract ((v.1 : ℝ) * α.1)),
      Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _)) |>.mpr
        (mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one _))⟩,
   ⟨Nat.floor ((M : ℝ) * Int.fract ((v.2 : ℝ) * α.2)),
      Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _)) |>.mpr
        (mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one _))⟩)

/-- Definitional unfolding of `torusBinColor`. -/
theorem torusBinColor_def (α : ℝ × ℝ) {M : ℕ} (hM : 0 < M) (v : ℤ × ℤ) :
    torusBinColor α hM v =
      (⟨Nat.floor ((M : ℝ) * Int.fract ((v.1 : ℝ) * α.1)),
          Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _)) |>.mpr
            (mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one _))⟩,
       ⟨Nat.floor ((M : ℝ) * Int.fract ((v.2 : ℝ) * α.2)),
          Nat.floor_lt (mul_nonneg (Nat.cast_nonneg M) (Int.fract_nonneg _)) |>.mpr
            (mul_lt_of_lt_one_right (by exact_mod_cast hM) (Int.fract_lt_one _))⟩) := rfl

/-- Vertices assigned the same torus bin lie within distance `< 1 / M` in `UnitAddTorus (Fin 2)`. -/
theorem dist_torusMap_lt_of_torusBinColor_eq (α : ℝ × ℝ) {M : ℕ} (hM : 0 < M) {u v : ℤ × ℤ}
    (heq : torusBinColor α hM u = torusBinColor α hM v) :
    dist (torusMap α u) (torusMap α v) < 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have h0 : Nat.floor ((M : ℝ) * Int.fract ((u.1 : ℝ) * α.1)) =
      Nat.floor ((M : ℝ) * Int.fract ((v.1 : ℝ) * α.1)) := by
    have h := congrArg (fun p : Fin M × Fin M ↦ (p.1 : ℕ)) heq
    simpa [torusBinColor] using h
  have h1 : Nat.floor ((M : ℝ) * Int.fract ((u.2 : ℝ) * α.2)) =
      Nat.floor ((M : ℝ) * Int.fract ((v.2 : ℝ) * α.2)) := by
    have h := congrArg (fun p : Fin M × Fin M ↦ (p.2 : ℕ)) heq
    simpa [torusBinColor] using h
  rw [dist_pi_lt_iff (div_pos one_pos hM_pos)]
  intro i
  fin_cases i
  · change dist (torusMap α u 0) (torusMap α v 0) < 1 / (M : ℝ)
    rw [torusMap_apply_zero, torusMap_apply_zero, dist_coe_unitAddCircle]
    exact same_bin_dist_lt hM h0
  · change dist (torusMap α u 1) (torusMap α v 1) < 1 / (M : ℝ)
    rw [torusMap_apply_one, torusMap_apply_one, dist_coe_unitAddCircle]
    exact same_bin_dist_lt hM h1

/-- Proper `(Fin M × Fin M)`-colouring of `intDistanceGraph D` whenever `1 / M < δ / 2` and
`α` witnesses `IsLonelyWith D δ`. -/
noncomputable def torusBinColoring {D : Set (ℤ × ℤ)} {α : ℝ × ℝ} {δ : ℝ} {M : ℕ}
    (hM : 0 < M) (hM_δ : 1 / (M : ℝ) < δ / 2)
    (hα : ∀ d ∈ D, δ ≤ Real.distInt ((d.1 : ℝ) * α.1 + (d.2 : ℝ) * α.2)) :
    (intDistanceGraph D).Coloring (Fin M × Fin M) :=
  SimpleGraph.Coloring.mk (torusBinColor α hM) fun {u v} hadj heq ↦ by
    have hge := dist_torusMap_ge_of_adj u v hα hadj
    have hlt := dist_torusMap_lt_of_torusBinColor_eq α hM heq
    linarith

/-- **Torus-bin colouring lemma**: if `D : Set (ℤ × ℤ)` is lonely with gap `δ > 0`, then
`intDistanceGraph D` is `(Nat.floor (2 / δ) + 1) ^ 2`-colourable. -/
theorem colorable_of_isLonelyWith {D : Set (ℤ × ℤ)} {δ : ℝ} (hD : IsLonelyWith D δ) :
    (intDistanceGraph D).Colorable ((Nat.floor (2 / δ) + 1) ^ 2) := by
  obtain ⟨α, _, _, hδ, hα⟩ := hD
  let M : ℕ := Nat.floor (2 / δ) + 1
  have hM_pos : 0 < M := Nat.succ_pos _
  have hM_real : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have h2_lt : 2 / δ < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 / δ)
  have hM_δ : 1 / (M : ℝ) < δ / 2 := by
    have hmul : 2 < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp h2_lt
    have h1 : 1 < (δ / 2) * (M : ℝ) := by linarith
    exact (div_lt_iff₀ hM_real).mpr (by linarith)
  have hcol := (torusBinColoring hM_pos hM_δ hα).colorable
  simpa [M, sq, Fintype.card_prod, Fintype.card_fin] using hcol

/-- **Torus-bin colouring lemma** (chromatic-number form): if `D : Set (ℤ × ℤ)` is lonely with
gap `δ > 0`, then `(intDistanceGraph D).chromaticNumber ≤ ((Nat.floor (2 / δ) + 1) ^ 2 : ℕ)`. -/
theorem chromaticNumber_le_of_isLonelyWith {D : Set (ℤ × ℤ)} {δ : ℝ} (hD : IsLonelyWith D δ) :
    (intDistanceGraph D).chromaticNumber ≤ (((Nat.floor (2 / δ) + 1) ^ 2 : ℕ) : ℕ∞) :=
  (colorable_of_isLonelyWith hD).chromaticNumber_le

end Papers.arxiv_2606_22539
