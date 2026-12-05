module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Benedek Kovács,
"A superlinear improvement on line-free sets in $\mathbb{F}_p^3$", arXiv:2605.23437 (v2),
https://arxiv.org/abs/2605.23437. Original paper copyright (c) 2026 Benedek Kovács, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2605_23437.PlanarBlocking
public import Mathlib.Analysis.Real.Sqrt

/-!
# Three-Dimensional Line-Free Set Construction (`arXiv:2605.23437v2`, Section 2)

Formalizes the 3-dimensional layered constructions `S*` and `S = S* \ D` and their cardinality
identities and integer lower bounds from Section 2 of Benedek Kovács, *"A superlinear improvement
on line-free sets in $\mathbb{F}_p^3$"* (`arXiv:2605.23437v2`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_23437.layerPoint`, `Papers.arxiv_2605_23437.layerSet`,
  `Papers.arxiv_2605_23437.setLayer`, `Papers.arxiv_2605_23437.card_eq_sum_card_layerSet`:
  planar layer decomposition `T_i = {(y, z) ∈ (ZMod p)^2 : (i, y, z) ∈ T}` of subsets of
  `Fin 3 → ZMod p`.
- `Papers.arxiv_2605_23437.blockR`, `Papers.arxiv_2605_23437.blockS`,
  `Papers.arxiv_2605_23437.blockL`, `Papers.arxiv_2605_23437.blockR_eq_natFloor_sqrt`,
  `Papers.arxiv_2605_23437.blockS_eq_natFloor`,
  `Papers.arxiv_2605_23437.blockL_eq_natFloor_quarter_sqrt`: block parameters `r = ⌊√p⌋`,
  `s = ⌊(p - 2) / r⌋`, and `ℓ = ⌊(1 / 4) √p⌋` together with real-floor characterizations and
  integer parameter bounds for `17 ≤ p`.
- `Papers.arxiv_2605_23437.specialShift`, `Papers.arxiv_2605_23437.specialBlockingLayer`,
  `Papers.arxiv_2605_23437.isBlockingSet_specialBlockingLayer`,
  `Papers.arxiv_2605_23437.initialLayer`, `Papers.arxiv_2605_23437.initialSetFinset`:
  planar blocking sets `A_i` and initial 3-dimensional construction `S*`.
- `Papers.arxiv_2605_23437.badThirdCoord`, `Papers.arxiv_2605_23437.tripleVaryDeletion`,
  `Papers.arxiv_2605_23437.improvedLineFreeSet`: collinearity third-coordinate formula `k₁`,
  deletion set `D`, and modified 3-dimensional construction `S = S* \ D`.
- `Papers.arxiv_2605_23437.card_specialBlockingLayer`,
  `Papers.arxiv_2605_23437.card_initialSetFinset`,
  `Papers.arxiv_2605_23437.card_tripleVaryDeletion_le`,
  `Papers.arxiv_2605_23437.card_improvedLineFreeSet_ge`: exact cardinalities of `A_i` and `S*`,
  upper bound `ℓ(ℓ - 1)(s + 1)` on `|D|`, and integer lower bound on `|S|` for `17 ≤ p`.

## Source correspondence

- `main.tex` (`arXiv:2605.23437v2`):
  - Section 2 parameters and layer decomposition (Proof of Theorem 1.2): `blockR`, `blockS`,
    `blockL`, `four_le_blockR`, `one_le_blockS`, `one_le_blockL`, `layerPoint`, `layerSet`,
    `setLayer`, `card_eq_sum_card_layerSet`.
  - Section 2 initial construction `S*` and planar blocking sets `A_i`: `specialShift`,
    `specialBlockingLayer`, `isBlockingSet_specialBlockingLayer`, `initialLayer`,
    `initialSetFinset`.
  - Section 2 collinearity deletion set `D` and final set `S`: `badThirdCoord`,
    `badThirdCoord_eq_div`, `tripleVaryDeletion`, `improvedLineFreeSet`.
  - Section 2 layer-by-layer cardinality count and integer lower bound:
    `card_specialBlockingLayer`, `card_initialLayer_lower`, `card_initialLayer_middle`,
    `card_initialLayer_top`, `card_initialSetFinset`, `card_tripleVaryDeletion_le`,
    `card_improvedLineFreeSet_ge`.
-/

public section

open scoped Affine

namespace Papers.arxiv_2605_23437

open PaperLib.AffineBlocking

/-! ### 1. Layer infrastructure in `Fin 3 → ZMod p` -/

section LayerInfrastructure

/-- Embed a planar point `yz : Fin 2 → ZMod p` into layer `i : ZMod p` of `Fin 3 → ZMod p`. -/
def layerPoint {p : ℕ} (i : ZMod p) (yz : Fin 2 → ZMod p) : Fin 3 → ZMod p := ![i, yz 0, yz 1]

/-- Definitional unfolding of `Papers.arxiv_2605_23437.layerPoint`. -/
theorem layerPoint_def {p : ℕ} (i : ZMod p) (yz : Fin 2 → ZMod p) :
    layerPoint i yz = ![i, yz 0, yz 1] := by rfl

/-- Zero-th coordinate of `layerPoint i yz`. -/
@[simp, grind =]
theorem layerPoint_zero {p : ℕ} (i : ZMod p) (yz : Fin 2 → ZMod p) : layerPoint i yz 0 = i := by rfl

/-- First coordinate of `layerPoint i yz`. -/
@[simp, grind =]
theorem layerPoint_one {p : ℕ} (i : ZMod p) (yz : Fin 2 → ZMod p) :
    layerPoint i yz 1 = yz 0 := by rfl

/-- Second coordinate of `layerPoint i yz`. -/
@[simp, grind =]
theorem layerPoint_two {p : ℕ} (i : ZMod p) (yz : Fin 2 → ZMod p) :
    layerPoint i yz 2 = yz 1 := by rfl

/-- For fixed `i : ZMod p`, `layerPoint i` is injective. -/
theorem layerPoint_injective {p : ℕ} (i : ZMod p) : Function.Injective (layerPoint i) := by
  intro _ _ h; ext j; fin_cases j <;> [exact congrFun h 1; exact congrFun h 2]

/-- Equality characterization for `layerPoint`. -/
@[simp]
theorem layerPoint_inj {p : ℕ} {i₁ i₂ : ZMod p} {yz₁ yz₂ : Fin 2 → ZMod p} :
    layerPoint i₁ yz₁ = layerPoint i₂ yz₂ ↔ i₁ = i₂ ∧ yz₁ = yz₂ := by
  refine ⟨fun h ↦ ⟨congrFun h 0, ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  ext j; fin_cases j <;> [exact congrFun h 1; exact congrFun h 2]

/-- Any vector `v : Fin 3 → ZMod p` equals `layerPoint (v 0) ![v 1, v 2]`. -/
theorem layerPoint_self {p : ℕ} (v : Fin 3 → ZMod p) : layerPoint (v 0) ![v 1, v 2] = v := by
  ext j; fin_cases j <;> rfl

/-- The `i`-th finite layer `T_i` of `T : Finset (Fin 3 → ZMod p)`. -/
def layerSet {p : ℕ} [NeZero p] (T : Finset (Fin 3 → ZMod p)) (i : ZMod p) :
    Finset (Fin 2 → ZMod p) := Finset.univ.filter fun yz ↦ layerPoint i yz ∈ T

/-- Definitional unfolding of `Papers.arxiv_2605_23437.layerSet`. -/
theorem layerSet_def {p : ℕ} [NeZero p] (T : Finset (Fin 3 → ZMod p)) (i : ZMod p) :
    layerSet T i = Finset.univ.filter fun yz ↦ layerPoint i yz ∈ T := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.layerSet`. -/
@[simp, grind =]
theorem mem_layerSet_iff {p : ℕ} [NeZero p] {T : Finset (Fin 3 → ZMod p)} {i : ZMod p}
    {yz : Fin 2 → ZMod p} : yz ∈ layerSet T i ↔ layerPoint i yz ∈ T := by simp [layerSet_def]

/-- The cardinality of `T : Finset (Fin 3 → ZMod p)` equals the sum of its layer sizes. -/
theorem card_eq_sum_card_layerSet {p : ℕ} [NeZero p] (T : Finset (Fin 3 → ZMod p)) :
    T.card = ∑ i : ZMod p, (layerSet T i).card := by
  have hpart : T = (Finset.univ : Finset (ZMod p)).biUnion
      fun i ↦ (layerSet T i).image (layerPoint i) := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, mem_layerSet_iff,
      true_and]
    exact ⟨fun hv ↦ ⟨v 0, ![v 1, v 2], by rwa [layerPoint_self v], layerPoint_self v⟩,
      fun ⟨_, _, hyz, h⟩ ↦ h ▸ hyz⟩
  conv_lhs => rw [hpart]
  rw [Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.card_image_of_injective _ (layerPoint_injective i)
  · intro i _ j _ hij
    change Disjoint ((layerSet T i).image (layerPoint i)) ((layerSet T j).image (layerPoint j))
    rw [Finset.disjoint_left]; intro v hvi hvj
    rcases Finset.mem_image.mp hvi with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp hvj with ⟨_, _, heq⟩
    exact hij ((layerPoint_inj.mp heq).1).symm

/-- The `i`-th set layer `T_i` of `T : Set (Fin 3 → ZMod p)`. -/
def setLayer {p : ℕ} (T : Set (Fin 3 → ZMod p)) (i : ZMod p) : Set (Fin 2 → ZMod p) :=
  {yz | layerPoint i yz ∈ T}

/-- Definitional unfolding of `Papers.arxiv_2605_23437.setLayer`. -/
theorem setLayer_def {p : ℕ} (T : Set (Fin 3 → ZMod p)) (i : ZMod p) :
    setLayer T i = {yz | layerPoint i yz ∈ T} := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.setLayer`. -/
@[simp, grind =]
theorem mem_setLayer_iff {p : ℕ} {T : Set (Fin 3 → ZMod p)} {i : ZMod p}
    {yz : Fin 2 → ZMod p} : yz ∈ setLayer T i ↔ layerPoint i yz ∈ T := by rfl

/-- Set coercion of `layerSet T i` coincides with `setLayer (T : Set _) i`. -/
@[simp]
theorem coe_layerSet {p : ℕ} [NeZero p] (T : Finset (Fin 3 → ZMod p)) (i : ZMod p) :
    (layerSet T i : Set (Fin 2 → ZMod p)) = setLayer (T : Set (Fin 3 → ZMod p)) i := by
  ext yz; simp

end LayerInfrastructure

/-! ### 2. Block parameters `r`, `s`, `ℓ` and basic bounds -/

section BlockParameters

/-- Grid width parameter `r = ⌊√p⌋`. -/
def blockR (p : ℕ) : ℕ := Nat.sqrt p

/-- Definitional unfolding of `Papers.arxiv_2605_23437.blockR`. -/
theorem blockR_def (p : ℕ) : blockR p = Nat.sqrt p := by rfl

/-- Vertical step count parameter `s = ⌊(p - 2) / r⌋`. -/
def blockS (p : ℕ) : ℕ := (p - 2) / blockR p

/-- Definitional unfolding of `Papers.arxiv_2605_23437.blockS`. -/
theorem blockS_def (p : ℕ) : blockS p = (p - 2) / blockR p := by rfl

/-- Special layer count parameter `ℓ = ⌊(1/4) √p⌋`. -/
def blockL (p : ℕ) : ℕ := Nat.sqrt (p / 16)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.blockL`. -/
theorem blockL_def (p : ℕ) : blockL p = Nat.sqrt (p / 16) := by rfl

/-- Real-floor form of `blockR p`. -/
theorem blockR_eq_natFloor_sqrt (p : ℕ) : blockR p = ⌊Real.sqrt (p : ℝ)⌋₊ := by
  rw [blockR_def, Real.nat_floor_real_sqrt_eq_nat_sqrt]

/-- Real-floor form of `blockS p` for `2 ≤ p`. -/
theorem blockS_eq_natFloor {p : ℕ} (hp : 2 ≤ p) :
    blockS p = ⌊((p : ℝ) - 2) / (blockR p : ℝ)⌋₊ := by
  rw [blockS_def, show ((p : ℝ) - 2) = ((p - 2 : ℕ) : ℝ) by rw [Nat.cast_sub hp]; norm_num]
  rcases Nat.eq_zero_or_pos (blockR p) with hr0 | hr
  · simp [hr0]
  · set n := p - 2; set r := blockR p
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    symm; rw [Nat.floor_eq_iff (by positivity)]
    refine ⟨(le_div_iff₀ hr_pos).mpr (by exact_mod_cast Nat.div_mul_le_self n r), ?_⟩
    rw [div_lt_iff₀ hr_pos]
    have hmod := Nat.mod_lt n hr; have hdiv := Nat.div_add_mod n r
    have hmul : (n / r + 1) * r = r * (n / r) + r := by ring
    exact_mod_cast (by omega : n < (n / r + 1) * r)

/-- Real-floor form of `blockL p`. -/
theorem blockL_eq_natFloor_quarter_sqrt (p : ℕ) :
    blockL p = ⌊(1 / 4 : ℝ) * Real.sqrt (p : ℝ)⌋₊ := by
  rw [blockL_def]; set k := Nat.sqrt (p / 16)
  have hle_nat : 16 * (k * k) ≤ p := by
    have h1 : 16 * (k * k) ≤ 16 * (p / 16) := Nat.mul_le_mul_left 16 (Nat.sqrt_le (p / 16))
    have h2 : p / 16 * 16 ≤ p := Nat.div_mul_le_self p 16; omega
  have hlt_nat : p < 16 * ((k + 1) * (k + 1)) := by
    have := (Nat.div_lt_iff_lt_mul (by norm_num : 0 < 16)).mp (Nat.lt_succ_sqrt (p / 16)); linarith
  symm; rw [Nat.floor_eq_iff (by positivity)]; refine ⟨?_, ?_⟩
  · have hsq : (4 * (k : ℝ)) ^ 2 = ((16 * (k * k) : ℕ) : ℝ) := by push_cast; ring
    linarith [Real.le_sqrt_of_sq_le (hsq ▸ (Nat.cast_le.mpr hle_nat :
      ((16 * (k * k) : ℕ) : ℝ) ≤ p))]
  · have hsq : (4 * ((k : ℝ) + 1)) ^ 2 = ((16 * ((k + 1) * (k + 1)) : ℕ) : ℝ) := by
      push_cast; ring
    linarith [Real.sqrt_lt' (by positivity) |>.mpr (hsq ▸ (Nat.cast_lt.mpr hlt_nat :
      (p : ℝ) < ((16 * ((k + 1) * (k + 1)) : ℕ) : ℝ)))]

/-- For `17 ≤ p`, `4 ≤ blockR p`. -/
theorem four_le_blockR {p : ℕ} (hp : 17 ≤ p) : 4 ≤ blockR p := by
  rw [blockR_def, Nat.le_sqrt]; omega

/-- For `17 ≤ p`, `1 ≤ blockS p`. -/
theorem one_le_blockS {p : ℕ} (hp : 17 ≤ p) : 1 ≤ blockS p := by
  rw [blockS_def]
  have hr4 := four_le_blockR hp; have hr_sq : blockR p * blockR p ≤ p := Nat.sqrt_le p
  have h4r : 4 * blockR p ≤ blockR p * blockR p := Nat.mul_le_mul_right _ hr4
  exact Nat.div_pos (by omega) (by omega)

/-- For `17 ≤ p`, `1 ≤ blockL p`. -/
theorem one_le_blockL {p : ℕ} (hp : 17 ≤ p) : 1 ≤ blockL p := by
  rw [blockL_def, Nat.le_sqrt]; omega

/-- For all `p`, `blockL p * blockR p ≤ p / 4`. -/
theorem blockL_mul_blockR_le_div_four (p : ℕ) : blockL p * blockR p ≤ p / 4 := by
  have hl_sq : 16 * (blockL p * blockL p) ≤ p := by
    have h1 : blockL p * blockL p ≤ p / 16 := by rw [blockL_def]; exact Nat.sqrt_le (p / 16)
    have h2 := Nat.div_mul_le_self p 16; omega
  have hr_sq : blockR p * blockR p ≤ p := by rw [blockR_def]; exact Nat.sqrt_le p
  have hprod : (4 * (blockL p * blockR p)) * (4 * (blockL p * blockR p)) ≤ p * p := by
    rw [show (4 * (blockL p * blockR p)) * (4 * (blockL p * blockR p)) =
      (16 * (blockL p * blockL p)) * (blockR p * blockR p) by ring]
    exact Nat.mul_le_mul hl_sq hr_sq
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)

/-- For `17 ≤ p`, `blockL p * blockR p - 1 < p - 1`. -/
theorem blockL_mul_blockR_pred_lt_pred {p : ℕ} (hp : 17 ≤ p) :
    blockL p * blockR p - 1 < p - 1 := by
  have := blockL_mul_blockR_le_div_four p; omega

/-- For all `p`, `blockS p * blockR p ≤ p - 2`. -/
theorem blockS_mul_blockR_le (p : ℕ) : blockS p * blockR p ≤ p - 2 := by
  rw [blockS_def]; exact Nat.div_mul_le_self (p - 2) (blockR p)

/-- For `17 ≤ p`, `p - 1 ≤ (blockS p + 1) * blockR p`. -/
theorem pred_le_blockS_add_one_mul_blockR {p : ℕ} (hp : 17 ≤ p) :
    p - 1 ≤ (blockS p + 1) * blockR p := by
  have hr : 0 < blockR p := by have := four_le_blockR hp; omega
  have hmod : (p - 2) % blockR p < blockR p := Nat.mod_lt (p - 2) hr
  have hdiv : blockR p * blockS p + (p - 2) % blockR p = p - 2 :=
    Nat.div_add_mod (p - 2) (blockR p)
  have hmul : (blockS p + 1) * blockR p = blockR p * blockS p + blockR p := by ring
  omega

/-- For `2 ≤ p`, `blockL p + 2 ≤ p`. -/
theorem blockL_add_two_le {p : ℕ} (hp : 2 ≤ p) : blockL p + 2 ≤ p := by
  rcases lt_or_ge p 16 with h16 | h16
  · rw [blockL_def, Nat.div_eq_of_lt h16, Nat.sqrt_zero]; omega
  · have h1 : blockL p * blockL p ≤ p / 16 := by rw [blockL_def]; exact Nat.sqrt_le (p / 16)
    have h2 : 1 ≤ blockL p := by rw [blockL_def, Nat.le_sqrt]; omega
    have h3 := Nat.le_mul_self (blockL p); omega

/-- For `17 ≤ p`, `blockL p ≤ blockS p`. -/
theorem blockL_le_blockS {p : ℕ} (hp : 17 ≤ p) : blockL p ≤ blockS p := by
  have hr : 0 < blockR p := by have := four_le_blockR hp; omega
  have hmul := blockL_mul_blockR_le_div_four p
  exact (Nat.le_div_iff_mul_le hr).mpr (by omega)

end BlockParameters

/-! ### 3. Construction of `A_i`, `S*`, `D`, and `S` -/

section ThreeDimConstruction

/-- The shift `t = (i - (p - ℓ - 1)) * r` used in layer `i ∈ [p - ℓ - 1, p - 2]`. -/
def specialShift (p i : ℕ) : ℕ := (i - (p - blockL p - 1)) * blockR p

/-- Definitional unfolding of `Papers.arxiv_2605_23437.specialShift`. -/
theorem specialShift_def (p i : ℕ) :
    specialShift p i = (i - (p - blockL p - 1)) * blockR p := by rfl

/-- For `17 ≤ p` and `i ≤ p - 2`, `specialShift p i + blockR p ≤ blockL p * blockR p`. -/
theorem specialShift_add_blockR_le {p i : ℕ} (hp : 17 ≤ p) (hi : i ≤ p - 2) :
    specialShift p i + blockR p ≤ blockL p * blockR p := by
  have hl1 := one_le_blockL hp; have hl2 := blockL_add_two_le (by omega : 2 ≤ p)
  have hstep : i - (p - blockL p - 1) + 1 ≤ blockL p := by omega
  rw [specialShift_def, show (i - (p - blockL p - 1)) * blockR p + blockR p =
    (i - (p - blockL p - 1) + 1) * blockR p by ring]
  exact Nat.mul_le_mul_right (blockR p) hstep

/-- The planar blocking set `A_i` removed from layer `i ∈ [p - ℓ - 1, p - 2]` of `S*`. -/
def specialBlockingLayer (p i : ℕ) [NeZero p] : Finset (Fin 2 → ZMod p) :=
  planarMainDiag p ∪
    planarProd
      (insert ((p - 1 : ℕ) : ZMod p)
        (zmodInterval p (specialShift p i) (specialShift p i + blockR p - 1)))
      (zmodStepSet p (blockR p) (blockS p)) ∪
    planarProd (zmodInterval p 0 (blockL p * blockR p - 1)) {((p - 1 : ℕ) : ZMod p)}

/-- Definitional unfolding of `Papers.arxiv_2605_23437.specialBlockingLayer`. -/
theorem specialBlockingLayer_def (p i : ℕ) [NeZero p] :
    specialBlockingLayer p i =
      planarMainDiag p ∪
        planarProd
          (insert ((p - 1 : ℕ) : ZMod p)
            (zmodInterval p (specialShift p i) (specialShift p i + blockR p - 1)))
          (zmodStepSet p (blockR p) (blockS p)) ∪
        planarProd (zmodInterval p 0 (blockL p * blockR p - 1)) {((p - 1 : ℕ) : ZMod p)} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.specialBlockingLayer`. -/
@[simp, grind =]
theorem mem_specialBlockingLayer_iff {p i : ℕ} [NeZero p] {v : Fin 2 → ZMod p} :
    v ∈ specialBlockingLayer p i ↔
      v 0 = v 1 ∨
        ((v 0 = ((p - 1 : ℕ) : ZMod p) ∨
            v 0 ∈ zmodInterval p (specialShift p i) (specialShift p i + blockR p - 1)) ∧
          v 1 ∈ zmodStepSet p (blockR p) (blockS p)) ∨
        (v 0 ∈ zmodInterval p 0 (blockL p * blockR p - 1) ∧
          v 1 = ((p - 1 : ℕ) : ZMod p)) := by
  simp only [specialBlockingLayer_def, Finset.mem_union, mem_planarMainDiag_iff,
    mem_planarProd_iff, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- For `17 ≤ p` and `i ≤ p - 2`, `specialBlockingLayer p i` contains
`diagonalGridBlockingFinset p (specialShift p i)`. -/
theorem diagonalGridBlockingFinset_subset_specialBlockingLayer {p i : ℕ} [NeZero p]
    (hp : 17 ≤ p) (hi : i ≤ p - 2) :
    diagonalGridBlockingFinset p (specialShift p i) ⊆ specialBlockingLayer p i := by
  intro v hv
  rw [mem_diagonalGridBlockingFinset_iff] at hv; rw [mem_specialBlockingLayer_iff]
  rcases hv with hdiag | ⟨hv0, hv1⟩
  · exact Or.inl hdiag
  · rcases hv1 with hpred | hstep
    · have h1 := specialShift_add_blockR_le hp hi; rw [← blockR_def] at hv0
      exact Or.inr (Or.inr ⟨zmodInterval_mono (Nat.zero_le _) (by omega) hv0, hpred⟩)
    · exact Or.inr (Or.inl ⟨Or.inr (by rwa [blockR_def]), hstep⟩)

/-- For prime `p ≥ 17` and `i ≤ p - 2`, `specialBlockingLayer p i` is a `1`-blocking set in
`Fin 2 → ZMod p`. -/
theorem isBlockingSet_specialBlockingLayer {p i : ℕ} [Fact p.Prime] (hp : 17 ≤ p)
    (hi : i ≤ p - 2) :
    IsBlockingSet (ZMod p) 1 (specialBlockingLayer p i : Set (Fin 2 → ZMod p)) := by
  have ht : specialShift p i ≤ p - Nat.sqrt p := by
    have h1 := specialShift_add_blockR_le hp hi
    have h2 := blockL_mul_blockR_le_div_four p
    rw [← blockR_def]; omega
  exact (isBlockingSet_diagonalGridBlockingFinset ht).mono
    (Finset.coe_subset.mpr (diagonalGridBlockingFinset_subset_specialBlockingLayer hp hi))

/-- The `i`-th layer `S*_i` of the initial 3-dimensional set `S*`. -/
noncomputable def initialLayer (p : ℕ) [NeZero p] (i : ZMod p) : Finset (Fin 2 → ZMod p) :=
  if i.val ≤ p - blockL p - 2 then standardSquare p
  else if i.val ≤ p - 2 then Finset.univ \ specialBlockingLayer p i.val
  else planarProd (zmodInterval p 0 (blockL p * blockR p - 1))
    (zmodStepSet p (blockR p) (blockS p))

/-- Definitional unfolding of `Papers.arxiv_2605_23437.initialLayer`. -/
theorem initialLayer_def (p : ℕ) [NeZero p] (i : ZMod p) :
    initialLayer p i =
      if i.val ≤ p - blockL p - 2 then standardSquare p
      else if i.val ≤ p - 2 then Finset.univ \ specialBlockingLayer p i.val
      else planarProd (zmodInterval p 0 (blockL p * blockR p - 1))
        (zmodStepSet p (blockR p) (blockS p)) := by rfl

/-- Lower layers `i.val ≤ p - blockL p - 2` of `initialLayer p` equal `standardSquare p`. -/
theorem initialLayer_of_le {p : ℕ} [NeZero p] {i : ZMod p} (hi : i.val ≤ p - blockL p - 2) :
    initialLayer p i = standardSquare p := by
  rw [initialLayer_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hi h

/-- Middle layers `p - blockL p - 1 ≤ i.val ≤ p - 2` of `initialLayer p` (when `2 ≤ p`) equal
`Finset.univ \ specialBlockingLayer p i.val`. -/
theorem initialLayer_of_middle {p : ℕ} [NeZero p] (hp : 2 ≤ p) {i : ZMod p}
    (hlo : p - blockL p - 1 ≤ i.val) (hhi : i.val ≤ p - 2) :
    initialLayer p i = Finset.univ \ specialBlockingLayer p i.val := by
  have hl2 := blockL_add_two_le hp; have hnot : ¬ i.val ≤ p - blockL p - 2 := by omega
  rw [initialLayer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hhi h

/-- Top layers `p - 2 < i.val` of `initialLayer p` equal `[0, ℓ r - 1] × {0, r, ..., s r}`. -/
theorem initialLayer_of_gt {p : ℕ} [NeZero p] {i : ZMod p} (hi : p - 2 < i.val) :
    initialLayer p i = planarProd (zmodInterval p 0 (blockL p * blockR p - 1))
      (zmodStepSet p (blockR p) (blockS p)) := by
  have hnot1 : ¬ i.val ≤ p - blockL p - 2 := by omega
  have hnot2 : ¬ i.val ≤ p - 2 := by omega
  rw [initialLayer_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot1,
    ite_eq_right_iff.mpr fun h ↦ absurd h hnot2]

/-- Top layer `(p - 1 : ZMod p)` of `initialLayer p` (when `2 ≤ p`) equals
`[0, ℓ r - 1] × {0, r, ..., s r}`. -/
theorem initialLayer_top {p : ℕ} [NeZero p] (hp : 2 ≤ p) :
    initialLayer p ((p - 1 : ℕ) : ZMod p) = planarProd
      (zmodInterval p 0 (blockL p * blockR p - 1)) (zmodStepSet p (blockR p) (blockS p)) := by
  have hval : (((p - 1 : ℕ) : ZMod p)).val = p - 1 := ZMod.val_natCast_of_lt (by omega)
  exact initialLayer_of_gt (by omega)

/-- The initial 3-dimensional set `S*` as a `Finset (Fin 3 → ZMod p)`. -/
noncomputable def initialSetFinset (p : ℕ) [NeZero p] : Finset (Fin 3 → ZMod p) :=
  Finset.univ.filter fun v ↦ ![v 1, v 2] ∈ initialLayer p (v 0)

/-- Definitional unfolding of `Papers.arxiv_2605_23437.initialSetFinset`. -/
theorem initialSetFinset_def (p : ℕ) [NeZero p] :
    initialSetFinset p = Finset.univ.filter fun v ↦ ![v 1, v 2] ∈ initialLayer p (v 0) := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.initialSetFinset`. -/
@[simp, grind =]
theorem mem_initialSetFinset_iff {p : ℕ} [NeZero p] {v : Fin 3 → ZMod p} :
    v ∈ initialSetFinset p ↔ ![v 1, v 2] ∈ initialLayer p (v 0) := by simp [initialSetFinset_def]

/-- Every finite layer of `initialSetFinset p` recovers `initialLayer p i`. -/
@[simp]
theorem layerSet_initialSetFinset (p : ℕ) [NeZero p] (i : ZMod p) :
    layerSet (initialSetFinset p) i = initialLayer p i := by
  ext yz; simp only [mem_layerSet_iff, mem_initialSetFinset_iff, layerPoint_zero,
    layerPoint_one, layerPoint_two]
  rw [show ![yz 0, yz 1] = yz by ext j; fin_cases j <;> rfl]

/-- The third coordinate `k₁` forced by collinearity of `(p - 1, j, k)`, `(i₁, p - 1, k₁)`,
and `(i₂, j₂, p - 1)`. -/
def badThirdCoord (p : ℕ) (i₁ i₂ k : ZMod p) : ZMod p :=
  ((p - 1 : ℕ) : ZMod p) +
    ((i₁ - i₂) * (((p - 1 : ℕ) : ZMod p) - i₂)⁻¹) * (k - ((p - 1 : ℕ) : ZMod p))

/-- Definitional unfolding of `Papers.arxiv_2605_23437.badThirdCoord`. -/
theorem badThirdCoord_def (p : ℕ) :
    badThirdCoord p = fun i₁ i₂ k ↦ ((p - 1 : ℕ) : ZMod p) +
      ((i₁ - i₂) * (((p - 1 : ℕ) : ZMod p) - i₂)⁻¹) * (k - ((p - 1 : ℕ) : ZMod p)) := by rfl

/-- Coordinate evaluation formula for `Papers.arxiv_2605_23437.badThirdCoord`. -/
@[simp, grind =]
theorem badThirdCoord_apply (p : ℕ) (i₁ i₂ k : ZMod p) :
    badThirdCoord p i₁ i₂ k = ((p - 1 : ℕ) : ZMod p) +
      ((i₁ - i₂) * (((p - 1 : ℕ) : ZMod p) - i₂)⁻¹) * (k - ((p - 1 : ℕ) : ZMod p)) := by rfl

/-- Division form of `badThirdCoord` when `p` is prime. -/
theorem badThirdCoord_eq_div {p : ℕ} [Fact p.Prime] (i₁ i₂ k : ZMod p) :
    badThirdCoord p i₁ i₂ k = ((p - 1 : ℕ) : ZMod p) +
      ((i₁ - i₂) / (((p - 1 : ℕ) : ZMod p) - i₂)) * (k - ((p - 1 : ℕ) : ZMod p)) := by
  rw [badThirdCoord_apply, div_eq_mul_inv]

/-- The set `D` of points `(i₁, p - 1, k₁)` deleted from `S*` to eliminate lines in which all
three coordinates vary. -/
def tripleVaryDeletion (p : ℕ) : Finset (Fin 3 → ZMod p) :=
  ((zmodInterval p (p - blockL p - 1) (p - 2) ×ˢ
      zmodInterval p (p - blockL p - 1) (p - 2) ×ˢ
      zmodStepSet p (blockR p) (blockS p)).filter fun x ↦ x.1 ≠ x.2.1).image
    fun x ↦ ![x.1, ((p - 1 : ℕ) : ZMod p), badThirdCoord p x.1 x.2.1 x.2.2]

/-- Definitional unfolding of `Papers.arxiv_2605_23437.tripleVaryDeletion`. -/
theorem tripleVaryDeletion_def (p : ℕ) :
    tripleVaryDeletion p =
      ((zmodInterval p (p - blockL p - 1) (p - 2) ×ˢ
          zmodInterval p (p - blockL p - 1) (p - 2) ×ˢ
          zmodStepSet p (blockR p) (blockS p)).filter fun x ↦ x.1 ≠ x.2.1).image
        fun x ↦ ![x.1, ((p - 1 : ℕ) : ZMod p), badThirdCoord p x.1 x.2.1 x.2.2] := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.tripleVaryDeletion`. -/
@[simp, grind =]
theorem mem_tripleVaryDeletion_iff {p : ℕ} {v : Fin 3 → ZMod p} :
    v ∈ tripleVaryDeletion p ↔
      ∃ i₁ ∈ zmodInterval p (p - blockL p - 1) (p - 2),
        ∃ i₂ ∈ zmodInterval p (p - blockL p - 1) (p - 2),
          ∃ k ∈ zmodStepSet p (blockR p) (blockS p),
            i₁ ≠ i₂ ∧ v = ![i₁, ((p - 1 : ℕ) : ZMod p), badThirdCoord p i₁ i₂ k] := by
  rw [tripleVaryDeletion_def, Finset.mem_image]; constructor
  · rintro ⟨⟨i₁, i₂, k⟩, hx, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product] at hx
    exact ⟨i₁, hx.1.1, i₂, hx.1.2.1, k, hx.1.2.2, hx.2, rfl⟩
  · rintro ⟨i₁, hi₁, i₂, hi₂, k, hk, hne, rfl⟩
    refine ⟨(i₁, i₂, k), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hi₁, hi₂, hk⟩, hne⟩

/-- The final improved line-free set `S = S* \ D` in `Fin 3 → ZMod p`. -/
noncomputable def improvedLineFreeSet (p : ℕ) [NeZero p] : Finset (Fin 3 → ZMod p) :=
  initialSetFinset p \ tripleVaryDeletion p

/-- Definitional unfolding of `Papers.arxiv_2605_23437.improvedLineFreeSet`. -/
theorem improvedLineFreeSet_def (p : ℕ) [NeZero p] :
    improvedLineFreeSet p = initialSetFinset p \ tripleVaryDeletion p := by rfl

/-- Membership characterization for `Papers.arxiv_2605_23437.improvedLineFreeSet`. -/
@[simp, grind =]
theorem mem_improvedLineFreeSet_iff {p : ℕ} [NeZero p] {v : Fin 3 → ZMod p} :
    v ∈ improvedLineFreeSet p ↔ v ∈ initialSetFinset p ∧ v ∉ tripleVaryDeletion p := by
  rw [improvedLineFreeSet_def, Finset.mem_sdiff]

/-- `improvedLineFreeSet p` is a subset of `initialSetFinset p`. -/
theorem improvedLineFreeSet_subset_initialSetFinset (p : ℕ) [NeZero p] :
    improvedLineFreeSet p ⊆ initialSetFinset p := by
  rw [improvedLineFreeSet_def]; exact Finset.sdiff_subset

/-- Each finite layer of `improvedLineFreeSet p` is a subset of `initialLayer p i`. -/
theorem layerSet_improvedLineFreeSet_subset (p : ℕ) [NeZero p] (i : ZMod p) :
    layerSet (improvedLineFreeSet p) i ⊆ initialLayer p i := by
  intro yz hyz; rw [← layerSet_initialSetFinset, mem_layerSet_iff]
  exact improvedLineFreeSet_subset_initialSetFinset p ((mem_layerSet_iff).mp hyz)

end ThreeDimConstruction

/-! ### 4. Cardinality calculations (`17 ≤ p`) -/

section CardinalityBounds

/-- Exact cardinality of `specialBlockingLayer p i` for `17 ≤ p` and `p - ℓ - 1 ≤ i ≤ p - 2`. -/
theorem card_specialBlockingLayer {p i : ℕ} [NeZero p] (hp : 17 ≤ p)
    (hlo : p - blockL p - 1 ≤ i) (hhi : i ≤ p - 2) :
    (specialBlockingLayer p i).card =
      p + (blockS p + 1) * (blockR p + 1) + blockL p * blockR p - 1 := by
  set r := blockR p; set s := blockS p; set ℓ := blockL p; set t := specialShift p i
  have hr4 : 4 ≤ r := four_le_blockR hp; have hl1 : 1 ≤ ℓ := one_le_blockL hp
  have hl2 : ℓ + 2 ≤ p := blockL_add_two_le (by omega); have hls : ℓ ≤ s := blockL_le_blockS hp
  have hsr_le : s * r ≤ p - 2 := blockS_mul_blockR_le p
  have hlr_pred : ℓ * r - 1 < p - 1 := blockL_mul_blockR_pred_lt_pred hp
  have htr_le : t + r ≤ ℓ * r := specialShift_add_blockR_le hp hhi
  have hr_pos : 0 < r := by omega
  have hsr_lt : s * r < p := by omega
  have hsr_succ : s * r + 1 < p := by omega
  have htr_lt_p : t + r - 1 < p := by omega
  let D := planarMainDiag p
  let G := planarProd (insert ((p - 1 : ℕ) : ZMod p) (zmodInterval p t (t + r - 1)))
    (zmodStepSet p r s)
  let H := planarProd (zmodInterval p 0 (ℓ * r - 1)) {((p - 1 : ℕ) : ZMod p)}
  have hnot_int : ((p - 1 : ℕ) : ZMod p) ∉ zmodInterval p t (t + r - 1) := by
    rw [mem_zmodInterval_iff_val htr_lt_p, ZMod.val_natCast_of_lt (by omega)]; omega
  have hG_card : G.card = (s + 1) * (r + 1) := by
    rw [card_planarProd, Finset.card_insert_of_notMem hnot_int, card_zmodInterval htr_lt_p,
      card_zmodStepSet hr_pos hsr_lt, show t + r - 1 + 1 - t = r by omega]; ring
  have hH_card : H.card = ℓ * r := by
    rw [card_planarProd, card_zmodInterval (by omega), Finset.card_singleton, mul_one]
    have := Nat.mul_pos hl1 hr_pos; omega
  have hGH_disj : Disjoint G H := by
    rw [Finset.disjoint_left]; intro v hvG hvH
    rw [mem_planarProd_iff] at hvG hvH; rw [Finset.mem_singleton] at hvH; rw [hvH.2] at hvG
    exact notMem_zmodStepSet_pred hsr_succ hvG.2
  have hDH_disj : Disjoint D H := by
    rw [Finset.disjoint_left]; intro v hvD hvH
    rw [mem_planarMainDiag_iff] at hvD; rw [mem_planarProd_iff, Finset.mem_singleton] at hvH
    have hv0_mem := hvH.1
    rw [hvD, hvH.2, mem_zmodInterval_iff_val (by omega),
      ZMod.val_natCast_of_lt (by omega)] at hv0_mem; omega
  set a := i - (p - ℓ - 1)
  have ha_l : a ≤ ℓ - 1 := by omega
  have ha_le_s : a ≤ s := by omega
  let q₀ : Fin 2 → ZMod p := ![((a * r : ℕ) : ZMod p), ((a * r : ℕ) : ZMod p)]
  have hDG_inter : D ∩ G = {q₀} := by
    ext v; rw [Finset.mem_inter, Finset.mem_singleton, mem_planarMainDiag_iff, mem_planarProd_iff,
      Finset.mem_insert]
    constructor
    · rintro ⟨hvD, hv0_pred | hv0_int, hv1⟩
      · exact absurd (by rw [← hv0_pred, hvD]; exact hv1) (notMem_zmodStepSet_pred hsr_succ)
      · rw [mem_zmodInterval_iff_val htr_lt_p] at hv0_int
        have hv0_step : v 0 ∈ zmodStepSet p r s := by rwa [hvD]
        rcases ((mem_zmodStepSet_iff_val hr_pos hsr_lt).mp hv0_step).1 with ⟨c, hval⟩
        have hc_eq : c = a := by
          have hc1 : a * r ≤ r * c := by rw [← hval]; exact hv0_int.1
          have hc2 : r * c < (a + 1) * r := by
            have : r * c ≤ t + r - 1 := by rw [← hval]; exact hv0_int.2
            have : (a + 1) * r = a * r + r := by ring
            have : t = a * r := by rfl
            omega
          nlinarith
        have hv0_eq : v 0 = ((a * r : ℕ) : ZMod p) := by
          rw [← ZMod.natCast_zmod_val (v 0), hval, hc_eq, mul_comm]
        ext j; fin_cases j <;> [simpa [q₀] using hv0_eq; simpa [q₀, ← hvD] using hv0_eq]
    · rintro rfl
      exact ⟨rfl, Or.inr (natCast_mem_zmodInterval (by rfl)
        (by change a * r ≤ a * r + r - 1; omega)), natCast_mul_mem_zmodStepSet ha_le_s⟩
  have hinter_card : (D ∩ (G ∪ H)).card = 1 := by
    rw [Finset.inter_union_distrib_left, Finset.disjoint_iff_inter_eq_empty.mp hDH_disj,
      Finset.union_empty, hDG_inter, Finset.card_singleton]
  have hcard_eq := Finset.card_union_add_card_inter D (G ∪ H)
  rw [show D ∪ (G ∪ H) = specialBlockingLayer p i by rw [specialBlockingLayer_def,
      Finset.union_assoc],
    hinter_card, card_planarMainDiag p, Finset.card_union_of_disjoint hGH_disj,
    hG_card, hH_card] at hcard_eq
  omega

/-- Cardinality of lower layers `i.val ≤ p - blockL p - 2` of `initialLayer p`. -/
theorem card_initialLayer_lower {p : ℕ} [NeZero p] {i : ZMod p}
    (hi : i.val ≤ p - blockL p - 2) : (initialLayer p i).card = (p - 1) ^ 2 := by
  rw [initialLayer_of_le hi, card_standardSquare]

/-- Cardinality of middle layers `p - blockL p - 1 ≤ i.val ≤ p - 2` of `initialLayer p`
for `17 ≤ p`. -/
theorem card_initialLayer_middle {p : ℕ} [NeZero p] (hp : 17 ≤ p) {i : ZMod p}
    (hlo : p - blockL p - 1 ≤ i.val) (hhi : i.val ≤ p - 2) :
    (initialLayer p i).card =
      p ^ 2 - (p + (blockS p + 1) * (blockR p + 1) + blockL p * blockR p - 1) := by
  rw [initialLayer_of_middle (by omega) hlo hhi,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, card_specialBlockingLayer hp hlo hhi]

/-- Cardinality of the top layer `(p - 1 : ZMod p)` of `initialLayer p` for `17 ≤ p`. -/
theorem card_initialLayer_top {p : ℕ} [NeZero p] (hp : 17 ≤ p) :
    (initialLayer p ((p - 1 : ℕ) : ZMod p)).card = (blockS p + 1) * (blockL p * blockR p) := by
  rw [initialLayer_top (by omega), card_planarProd]
  have hr4 := four_le_blockR hp; have hl1 := one_le_blockL hp
  have hlr_pred := blockL_mul_blockR_pred_lt_pred hp; have hsr_le := blockS_mul_blockR_le p
  rw [card_zmodInterval (by omega), card_zmodStepSet (by omega) (by omega)]
  have := Nat.mul_pos hl1 (by omega : 0 < blockR p)
  rw [show blockL p * blockR p - 1 + 1 - 0 = blockL p * blockR p by omega, mul_comm]

/-- Exact cardinality of `initialSetFinset p` for `17 ≤ p`. -/
theorem card_initialSetFinset (p : ℕ) [NeZero p] (hp : 17 ≤ p) :
    (initialSetFinset p).card =
      (p - blockL p - 1) * (p - 1) ^ 2 +
        blockL p * (p ^ 2 - (p + (blockS p + 1) * (blockR p + 1) + blockL p * blockR p - 1)) +
        (blockS p + 1) * (blockL p * blockR p) := by
  rw [card_eq_sum_card_layerSet, Finset.sum_congr rfl fun i _ ↦ by rw [layerSet_initialSetFinset]]
  have hl2 := blockL_add_two_le (by omega : 2 ≤ p)
  let A₀ := zmodInterval p 0 (p - blockL p - 2)
  let A₁ := zmodInterval p (p - blockL p - 1) (p - 2)
  let A₂ : Finset (ZMod p) := {((p - 1 : ℕ) : ZMod p)}
  have huniv : (Finset.univ : Finset (ZMod p)) = A₀ ∪ (A₁ ∪ A₂) := by
    ext i; simp only [Finset.mem_univ, Finset.mem_union, true_iff]; have hi_lt := i.val_lt
    by_cases h0 : i.val ≤ p - blockL p - 2
    · exact Or.inl ((mem_zmodInterval_iff_val (by omega)).mpr ⟨Nat.zero_le _, h0⟩)
    · by_cases h1 : i.val ≤ p - 2
      · exact Or.inr (Or.inl ((mem_zmodInterval_iff_val (by omega)).mpr ⟨by omega, h1⟩))
      · rw [← ZMod.natCast_zmod_val i, show i.val = p - 1 by omega]
        exact Or.inr (Or.inr (Finset.mem_singleton_self _))
  have hdisj12 : Disjoint A₁ A₂ := by
    rw [Finset.disjoint_singleton_right, mem_zmodInterval_iff_val (by omega),
      ZMod.val_natCast_of_lt (by omega)]; omega
  have hdisj0 : Disjoint A₀ (A₁ ∪ A₂) := by
    rw [Finset.disjoint_left]; intro i hi0 hi12; rw [mem_zmodInterval_iff_val (by omega)] at hi0
    rcases Finset.mem_union.mp hi12 with hi1 | hi2
    · rw [mem_zmodInterval_iff_val (by omega)] at hi1; omega
    · rw [Finset.mem_singleton] at hi2; rw [hi2, ZMod.val_natCast_of_lt (by omega)] at hi0; omega
  rw [huniv, Finset.sum_union hdisj0, Finset.sum_union hdisj12, Finset.sum_singleton]
  have hs0 : ∑ i ∈ A₀, (initialLayer p i).card = (p - blockL p - 1) * (p - 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun i hi ↦
        card_initialLayer_lower ((mem_zmodInterval_iff_val (by omega)).mp hi).2,
      Finset.sum_const, smul_eq_mul, card_zmodInterval (by omega),
      show p - blockL p - 2 + 1 - 0 = p - blockL p - 1 by omega]
  have hs1 : ∑ i ∈ A₁, (initialLayer p i).card =
      blockL p * (p ^ 2 - (p + (blockS p + 1) * (blockR p + 1) + blockL p * blockR p - 1)) := by
    rw [Finset.sum_congr rfl fun i hi ↦ by
        have h := (mem_zmodInterval_iff_val (by omega)).mp hi
        exact card_initialLayer_middle hp h.1 h.2,
      Finset.sum_const, smul_eq_mul, card_zmodInterval (by omega),
      show p - 2 + 1 - (p - blockL p - 1) = blockL p by omega]
  rw [hs0, hs1, card_initialLayer_top hp, ← add_assoc]

/-- Upper bound `(tripleVaryDeletion p).card ≤ ℓ * (ℓ - 1) * (s + 1)` for `17 ≤ p`. -/
theorem card_tripleVaryDeletion_le (p : ℕ) (hp : 17 ≤ p) :
    (tripleVaryDeletion p).card ≤ blockL p * (blockL p - 1) * (blockS p + 1) := by
  have hl2 := blockL_add_two_le (by omega : 2 ≤ p)
  have hr4 := four_le_blockR hp; have hsr_le := blockS_mul_blockR_le p
  set I := zmodInterval p (p - blockL p - 1) (p - 2)
  set K := zmodStepSet p (blockR p) (blockS p)
  let S_filt := (I ×ˢ I ×ˢ K).filter fun x : ZMod p × (ZMod p × ZMod p) ↦ x.1 ≠ x.2.1
  let g : (ZMod p × ZMod p) × ZMod p → ZMod p × (ZMod p × ZMod p) := fun x ↦ (x.1.1, x.1.2, x.2)
  have hsub : S_filt ⊆ (I.offDiag ×ˢ K).image g := by
    intro ⟨a, b, c⟩ hx; simp only [S_filt, Finset.mem_filter, Finset.mem_product] at hx
    exact Finset.mem_image.mpr ⟨((a, b), c), Finset.mem_product.mpr
      ⟨Finset.mem_offDiag.mpr ⟨hx.1.1, hx.1.2.1, hx.2⟩, hx.1.2.2⟩, rfl⟩
  have hI_card : I.card = blockL p := by rw [card_zmodInterval (by omega)]; omega
  have hK_card : K.card = blockS p + 1 := card_zmodStepSet (by omega) (by omega)
  have hoff_card : I.offDiag.card = blockL p * (blockL p - 1) := by
    rw [Finset.offDiag_card, hI_card]
    cases blockL p with
    | zero => simp
    | succ m =>
      have : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by ring_nf; omega
      simpa [Nat.succ_sub_one] using this
  calc
    (tripleVaryDeletion p).card ≤ S_filt.card := by
      rw [tripleVaryDeletion_def]; exact Finset.card_image_le
    _ ≤ ((I.offDiag ×ˢ K).image g).card := Finset.card_le_card hsub
    _ ≤ (I.offDiag ×ˢ K).card := Finset.card_image_le
    _ = I.offDiag.card * K.card := Finset.card_product _ _
    _ = blockL p * (blockL p - 1) * (blockS p + 1) := by rw [hoff_card, hK_card]

private theorem specialBlockingLayer_card_le_sq {p : ℕ} [NeZero p] (hp : 17 ≤ p) :
    p + (blockS p + 1) * (blockR p + 1) + blockL p * blockR p - 1 ≤ p ^ 2 := by
  have hl1 := one_le_blockL hp; have hl2 := blockL_add_two_le (by omega : 2 ≤ p)
  rw [← card_specialBlockingLayer hp (le_refl (p - blockL p - 1)) (by omega)]
  exact (Finset.card_le_univ _).trans_eq (by simp [ZMod.card])

/-- Integer lower bound on `(improvedLineFreeSet p).card` for `17 ≤ p`. -/
theorem card_improvedLineFreeSet_ge (p : ℕ) [NeZero p] (hp : 17 ≤ p) :
    (p - blockL p - 1 : ℤ) * (p - 1) ^ 2 +
        (blockL p : ℤ) * ((p : ℤ) ^ 2 - p - (blockS p + 1 : ℤ) * (blockR p + blockL p) -
          blockL p * blockR p + 1) +
        (blockS p + 1 : ℤ) * (blockL p * blockR p) ≤
      ((improvedLineFreeSet p).card : ℤ) := by
  have hl1 := one_le_blockL hp; have hl2 := blockL_add_two_le (by omega : 2 ≤ p)
  have hmid_le := specialBlockingLayer_card_le_sq hp
  have hmid_pos : 1 ≤ p + (blockS p + 1) * (blockR p + 1) + blockL p * blockR p := by omega
  have hsdiff : (initialSetFinset p).card ≤
      (improvedLineFreeSet p).card + (tripleVaryDeletion p).card := by
    rw [improvedLineFreeSet_def]
    have h1 := Finset.card_sdiff_add_card_inter (initialSetFinset p) (tripleVaryDeletion p)
    have h2 : (initialSetFinset p ∩ tripleVaryDeletion p).card ≤ (tripleVaryDeletion p).card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hz_del : ((tripleVaryDeletion p).card : ℤ) ≤
      (blockL p : ℤ) * ((blockL p : ℤ) - 1) * ((blockS p : ℤ) + 1) := by
    have hc := Int.ofNat_le.mpr (card_tripleVaryDeletion_le p hp)
    push_cast [hl1] at hc; exact hc
  have hz_init : ((initialSetFinset p).card : ℤ) =
      ((p : ℤ) - blockL p - 1) * ((p : ℤ) - 1) ^ 2 +
        (blockL p : ℤ) * ((p : ℤ) ^ 2 - ((p : ℤ) + ((blockS p : ℤ) + 1) * ((blockR p : ℤ) + 1) +
          (blockL p : ℤ) * (blockR p : ℤ) - 1)) +
        ((blockS p : ℤ) + 1) * ((blockL p : ℤ) * (blockR p : ℤ)) := by
    rw [congrArg Nat.cast (card_initialSetFinset p hp)]
    have h1 : 1 ≤ p := by omega
    have hsub1 : 1 ≤ p - blockL p := by omega
    have hsub2 : blockL p ≤ p := by omega
    push_cast [h1, hsub1, hsub2, hmid_le, hmid_pos]; ring
  calc
    (p - blockL p - 1 : ℤ) * (p - 1) ^ 2 +
        (blockL p : ℤ) * ((p : ℤ) ^ 2 - p - (blockS p + 1 : ℤ) * (blockR p + blockL p) -
          blockL p * blockR p + 1) +
        (blockS p + 1 : ℤ) * (blockL p * blockR p) =
        ((initialSetFinset p).card : ℤ) -
          (blockL p : ℤ) * ((blockL p : ℤ) - 1) * ((blockS p : ℤ) + 1) := by
      rw [hz_init]; ring
    _ ≤ ((initialSetFinset p).card : ℤ) - ((tripleVaryDeletion p).card : ℤ) := by linarith
    _ ≤ ((improvedLineFreeSet p).card : ℤ) := by omega

end CardinalityBounds

end Papers.arxiv_2605_23437
