module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Kush, "On the Tension Between
   Full-Rankness and Self-Reducibility for Set-Multilinear Polynomials", lipics-mfcs-2026-69, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2026.69. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Arithmetic.SigmaPi
public import CslibFrontier.Computability.Circuit.Arithmetic.WordPolynomial
public import Papers.lipics_mfcs_2026_69.Definitions
import CslibFrontier.Computability.Circuit.Arithmetic.SetMultilinear
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Positivity

/-!
# Midpoint Decompositions and Hardness Propagation

This module formalizes:

* The midpoint block set `midpointSet d = {i : Fin d | i < d / 2}` and its cardinality for even `d`.
* The minimum set-multilinear formula leaf size `minSMFormulaSize` (Section 1.2) built directly on
  `Cslib.Circuits.Arithmetic.SPFormula` and `Cslib.Circuits.Formula.leafSize`.
* **Equation (2)** (`imm_midpoint_decomp`, `imm_hasMidpointDecomposition`): the canonical width-`n`
  midpoint decomposition of `Cslib.Circuits.Arithmetic.imm K n (2 * m)`.
* **Proposition 12** (`smFormulaSize_le_two_mul_width`, `smFormulaSize_propagation_step`,
  `smFormulaSize_propagation_nat`, `smFormulaSize_propagation`): a width-`w` midpoint decomposition
  drives IMM-style lower bound propagation with multiplicative loss `(2 * w) ^ (a - b)`.
-/

public section

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

namespace Papers.lipics_mfcs_2026_69

/-! ### Midpoint block set -/

/-- The first half of blocks `{i : Fin d | i.val < d / 2}` (Definition 2, midpoint case). -/
@[expose] public def midpointSet (d : ℕ) : Finset (Fin d) :=
  Finset.univ.filter fun i : Fin d => i.val < d / 2

/-- Membership characterization for `midpointSet d`. -/
public theorem mem_midpointSet {d : ℕ} {i : Fin d} :
    i ∈ midpointSet d ↔ i.val < d / 2 := by
  simp [midpointSet]

/-- For any `d`, the midpoint set has cardinality `d / 2`. -/
public theorem card_midpointSet (d : ℕ) : (midpointSet d).card = d / 2 := by
  have heq : midpointSet d =
      (Finset.univ : Finset (Fin (d / 2))).map
        ⟨fun i : Fin (d / 2) => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.div_le_self d 2)⟩,
          fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩ := by
    ext x
    simp only [midpointSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact i.isLt
  rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- For even `d`, the complement of `midpointSet d` also has cardinality `d / 2`. -/
public theorem card_compl_midpointSet {d : ℕ} (hd : Even d) : (midpointSet d)ᶜ.card = d / 2 := by
  have h := Finset.card_add_card_compl (midpointSet d)
  rw [card_midpointSet, Fintype.card_fin] at h
  rcases hd with ⟨m, rfl⟩
  omega

/-! ### Minimum set-multilinear formula size and Proposition 12 -/

section FormulaSize

variable {K : Type*} [CommSemiring K] {m d : ℕ}

/-- The minimum leaf size `L_sm(f)` of a syntactically set-multilinear formula (`SPFormula`)
computing `f` on the block set `S`. -/
@[expose] public noncomputable def minSMFormulaSize (blk : Fin m → Fin d) (S : Finset (Fin d))
    (f : MvPolynomial (Fin m) K) : ℕ :=
  sInf {s : ℕ | ∃ F : SPFormula K m,
    F.IsSetMultilinear blk S ∧ F.polynomial = f ∧ F.leafSize = s}

/-- Combining two set-multilinear formulas on disjoint block sets `S` and `Sᶜ` with a product gate
yields a set-multilinear formula on `Finset.univ` whose leaf size is the sum of their leaf sizes. -/
private theorem exists_mul_smFormula {blk : Fin m → Fin d} {S : Finset (Fin d)}
    {F G : SPFormula K m} (hF : F.IsSetMultilinear blk S) (hG : G.IsSetMultilinear blk Sᶜ) :
    ∃ H : SPFormula K m,
      H.IsSetMultilinear blk Finset.univ ∧
      H.polynomial = F.polynomial * G.polynomial ∧
      H.leafSize = F.leafSize + G.leafSize := by
  let pair : Fin 2 → SPFormula K m := ![F, G]
  let T : Fin 2 → Finset (Fin d) := ![S, Sᶜ]
  refine ⟨SPFormula.mul pair, ?_, ?_, ?_⟩
  · rw [SPFormula.isSetMultilinear_mul_iff]
    refine ⟨T, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact disjoint_compl_right
      · exact disjoint_compl_left
      · exact absurd rfl hij
    · intro i
      fin_cases i
      · exact hF
      · exact hG
    · ext x
      simp only [Finset.mem_univ, Finset.mem_biUnion, true_and, Fin.exists_fin_two, T,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_compl, true_iff]
      exact em (x ∈ S)
  · simp [pair, Fin.prod_univ_two]
  · simp [SPFormula.mul, Formula.leafSize_gate, pair, Fin.sum_univ_two]

/-- **One-step propagation bound**: if `g = ∑ k : Fin w, L k * R k` with each `L k` (resp. `R k`)
computed by a set-multilinear formula on `S` (resp. `Sᶜ`) of leaf size at most `B`, then `g` is
computed by a set-multilinear formula on `Finset.univ` of leaf size at most `2 * w * B`. -/
public theorem exists_smFormula_of_decomp {blk : Fin m → Fin d} {S : Finset (Fin d)}
    {g : MvPolynomial (Fin m) K} {w B : ℕ}
    (L R : Fin w → MvPolynomial (Fin m) K)
    (hg : g = ∑ k : Fin w, L k * R k)
    (hL : ∀ k, ∃ F : SPFormula K m,
      F.IsSetMultilinear blk S ∧ F.polynomial = L k ∧ F.leafSize ≤ B)
    (hR : ∀ k, ∃ G : SPFormula K m,
      G.IsSetMultilinear blk Sᶜ ∧ G.polynomial = R k ∧ G.leafSize ≤ B) :
    ∃ H : SPFormula K m,
      H.IsSetMultilinear blk Finset.univ ∧ H.polynomial = g ∧ H.leafSize ≤ 2 * w * B := by
  classical
  have hterm : ∀ k : Fin w, ∃ H : SPFormula K m,
      H.IsSetMultilinear blk Finset.univ ∧ H.polynomial = L k * R k ∧ H.leafSize ≤ 2 * B := by
    intro k
    obtain ⟨F, hFsm, hFp, hFs⟩ := hL k
    obtain ⟨G, hGsm, hGp, hGs⟩ := hR k
    obtain ⟨H, hHsm, hHp, hHs⟩ := exists_mul_smFormula hFsm hGsm
    refine ⟨H, hHsm, by rw [hHp, hFp, hGp], by omega⟩
  choose H hHsm hHp hHs using hterm
  refine ⟨SPFormula.add (fun _ => (1 : K)) H, ?_, ?_, ?_⟩
  · exact SPFormula.IsSetMultilinear.add _ _ _ hHsm
  · simp only [SPFormula.polynomial_add, map_one, one_mul, hg]
    exact Finset.sum_congr rfl fun k _ => hHp k
  · calc (SPFormula.add (fun _ => (1 : K)) H).leafSize
        = ∑ k : Fin w, (H k).leafSize := by simp [SPFormula.add, Formula.leafSize_gate]
      _ ≤ ∑ _k : Fin w, (2 * B) := Finset.sum_le_sum fun k _ => hHs k
      _ = w * (2 * B) := by simp
      _ = 2 * w * B := by ring

/-- **Proposition 12, Equation (5)** (abstract single-step form):
`minSMFormulaSize blk Finset.univ g ≤ 2 * w * B`. -/
public theorem smFormulaSize_le_two_mul_width {blk : Fin m → Fin d} {S : Finset (Fin d)}
    {g : MvPolynomial (Fin m) K} {w B : ℕ}
    (L R : Fin w → MvPolynomial (Fin m) K)
    (hg : g = ∑ k : Fin w, L k * R k)
    (hL : ∀ k, ∃ F : SPFormula K m,
      F.IsSetMultilinear blk S ∧ F.polynomial = L k ∧ F.leafSize ≤ B)
    (hR : ∀ k, ∃ G : SPFormula K m,
      G.IsSetMultilinear blk Sᶜ ∧ G.polynomial = R k ∧ G.leafSize ≤ B) :
    minSMFormulaSize blk Finset.univ g ≤ 2 * w * B := by
  obtain ⟨H, hHsm, hHp, hHs⟩ := exists_smFormula_of_decomp L R hg hL hR
  refine le_trans ?_ hHs
  exact Nat.sInf_le ⟨H, hHsm, hHp, rfl⟩

/-- **Proposition 12 (Midpoint decomposition drives propagation)**, Equation (5) and iterated
natural-number form of Equation (6): for a family `g b` at degrees `2 ^ b` (`b ≤ a`), if each
`g (b + 1)` admits a width-`w` midpoint decomposition whose factors have set-multilinear formulas
of leaf size at most `L_sm(g b)`, then
`L_sm(g a) ≤ (2 * w) ^ (a - b) * L_sm(g b)`. -/
public theorem smFormulaSize_propagation_nat
    {vars : ℕ → ℕ}
    (blk : ∀ b, Fin (vars b) → Fin (2 ^ b))
    (g : ∀ b, MvPolynomial (Fin (vars b)) K)
    (w a : ℕ)
    (hstep : ∀ b, b < a →
      ∃ (L R : Fin w → MvPolynomial (Fin (vars (b + 1))) K),
        g (b + 1) = ∑ k : Fin w, L k * R k ∧
        (∀ k, ∃ F : SPFormula K (vars (b + 1)),
          F.IsSetMultilinear (blk (b + 1)) (midpointSet (2 ^ (b + 1))) ∧
          F.polynomial = L k ∧
          F.leafSize ≤ minSMFormulaSize (blk b) Finset.univ (g b)) ∧
        (∀ k, ∃ G : SPFormula K (vars (b + 1)),
          G.IsSetMultilinear (blk (b + 1)) (midpointSet (2 ^ (b + 1)))ᶜ ∧
          G.polynomial = R k ∧
          G.leafSize ≤ minSMFormulaSize (blk b) Finset.univ (g b)))
    {b : ℕ} (hba : b ≤ a) :
    minSMFormulaSize (blk a) Finset.univ (g a) ≤
      (2 * w) ^ (a - b) * minSMFormulaSize (blk b) Finset.univ (g b) := by
  induction a with
  | zero =>
    obtain rfl : b = 0 := Nat.le_zero.mp hba
    simp
  | succ a ih =>
    by_cases hlt : b ≤ a
    · obtain ⟨L, R, hg, hL, hR⟩ := hstep a (Nat.lt_succ_self a)
      have h1 : minSMFormulaSize (blk (a + 1)) Finset.univ (g (a + 1)) ≤
          2 * w * minSMFormulaSize (blk a) Finset.univ (g a) :=
        smFormulaSize_le_two_mul_width L R hg hL hR
      have h2 := ih (fun c hc => hstep c (Nat.lt_succ_of_lt hc)) hlt
      have hsub : a + 1 - b = (a - b) + 1 := by omega
      calc minSMFormulaSize (blk (a + 1)) Finset.univ (g (a + 1))
          ≤ 2 * w * minSMFormulaSize (blk a) Finset.univ (g a) := h1
        _ ≤ 2 * w * ((2 * w) ^ (a - b) * minSMFormulaSize (blk b) Finset.univ (g b)) :=
            Nat.mul_le_mul_left (2 * w) h2
        _ = (2 * w) ^ (a + 1 - b) * minSMFormulaSize (blk b) Finset.univ (g b) := by
            rw [hsub, pow_succ']; ring
    · obtain rfl : b = a + 1 := by omega
      simp

/-- **Proposition 12, Equation (6)** (real-valued ratio form): for `w ≥ 1` and `b ≤ a`,
`L_sm(g b) ≥ L_sm(g a) / (2 * w) ^ (a - b)`, where `a - b = log₂(2^a / 2^b)`. -/
public theorem smFormulaSize_propagation
    {vars : ℕ → ℕ}
    (blk : ∀ b, Fin (vars b) → Fin (2 ^ b))
    (g : ∀ b, MvPolynomial (Fin (vars b)) K)
    {w : ℕ} (hw : 1 ≤ w) (a : ℕ)
    (hstep : ∀ b, b < a →
      ∃ (L R : Fin w → MvPolynomial (Fin (vars (b + 1))) K),
        g (b + 1) = ∑ k : Fin w, L k * R k ∧
        (∀ k, ∃ F : SPFormula K (vars (b + 1)),
          F.IsSetMultilinear (blk (b + 1)) (midpointSet (2 ^ (b + 1))) ∧
          F.polynomial = L k ∧
          F.leafSize ≤ minSMFormulaSize (blk b) Finset.univ (g b)) ∧
        (∀ k, ∃ G : SPFormula K (vars (b + 1)),
          G.IsSetMultilinear (blk (b + 1)) (midpointSet (2 ^ (b + 1)))ᶜ ∧
          G.polynomial = R k ∧
          G.leafSize ≤ minSMFormulaSize (blk b) Finset.univ (g b)))
    {b : ℕ} (hba : b ≤ a) :
    (minSMFormulaSize (blk a) Finset.univ (g a) : ℝ) / ((2 * w : ℝ) ^ (a - b)) ≤
      (minSMFormulaSize (blk b) Finset.univ (g b) : ℝ) := by
  have hnat := smFormulaSize_propagation_nat blk g w a hstep hba
  have hpos : (0 : ℝ) < (2 * w : ℝ) ^ (a - b) := by positivity
  rw [div_le_iff₀ hpos, mul_comm]
  exact_mod_cast hnat

end FormulaSize

/-! ### Canonical midpoint decomposition of `IMM_{n, 2m}` (Equation (2)) -/

section IMMMidpoint

/-- Left half product `(X_0 ⋯ X_{m-1})_{0, k}` inside the variable ring of `IMM_{n, 2m}`. -/
@[expose] public noncomputable def immLeftFactor (K : Type*) [CommSemiring K] (n m : ℕ)
    [NeZero n] (k : Fin n) : MvPolynomial (Fin (m + m) × Fin n × Fin n) K :=
  (List.ofFn fun i : Fin m => immMatrix K n (m + m) (Fin.castAdd m i)).prod 0 k

/-- Right half product `(X_m ⋯ X_{2m-1})_{k, 0}` inside the variable ring of `IMM_{n, 2m}`. -/
@[expose] public noncomputable def immRightFactor (K : Type*) [CommSemiring K] (n m : ℕ)
    [NeZero n] (k : Fin n) : MvPolynomial (Fin (m + m) × Fin n × Fin n) K :=
  (List.ofFn fun i : Fin m => immMatrix K n (m + m) (Fin.natAdd m i)).prod k 0

variable {K : Type*} [CommSemiring K]

/-- **Equation (2)**: `IMM_{n, 2m}` equals the width-`n` midpoint sum
`∑ k : Fin n, immLeftFactor K n m k * immRightFactor K n m k`. -/
public theorem imm_midpoint_eq (n m : ℕ) [NeZero n] :
    imm K n (m + m) = ∑ k : Fin n, immLeftFactor K n m k * immRightFactor K n m k := by
  unfold imm immLeftFactor immRightFactor
  have hsplit : List.ofFn (immMatrix K n (m + m)) =
      List.ofFn (fun i : Fin m => immMatrix K n (m + m) (Fin.castAdd m i)) ++
      List.ofFn (fun i : Fin m => immMatrix K n (m + m) (Fin.natAdd m i)) := by
    rw [List.ofFn_add]
    rfl
  rw [hsplit, List.prod_append, Matrix.mul_apply]

/-- Helper: every entry of a product of `immMatrix` over a list of distinct blocks `l` is
set-multilinear on `l.toFinset`. -/
private theorem isSetMultilinear_immMatrix_list_prod {n d : ℕ} (l : List (Fin d))
    (hl : l.Nodup) (a c : Fin n) :
    IsSetMultilinear (Prod.fst : Fin d × Fin n × Fin n → Fin d) l.toFinset
      ((l.map (immMatrix K n d)).prod a c) := by
  induction l generalizing a c with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.toFinset_nil, Matrix.one_apply]
    split_ifs
    · exact IsSetMultilinear.one _
    · exact IsSetMultilinear.zero
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, Matrix.mul_apply]
    refine IsSetMultilinear.sum Finset.univ fun b _ => ?_
    have hX : IsSetMultilinear (Prod.fst : Fin d × Fin n × Fin n → Fin d) {i}
        (immMatrix K n d i a b) := by
      simpa [immMatrix] using
        isSetMultilinear_X (K := K) (Prod.fst : Fin d × Fin n × Fin n → Fin d) (i, a, b)
    have hdisj : Disjoint ({i} : Finset (Fin d)) l.toFinset := by
      simp [hl.1]
    have hmul := hX.mul (ih hl.2 b c) hdisj
    rwa [Finset.singleton_union] at hmul

/-- `immLeftFactor K n m k` is set-multilinear on `midpointSet (m + m)`. -/
public theorem isSetMultilinear_immLeftFactor (n m : ℕ) [NeZero n] (k : Fin n) :
    IsSetMultilinear (Prod.fst : Fin (m + m) × Fin n × Fin n → Fin (m + m))
      (midpointSet (m + m)) (immLeftFactor K n m k) := by
  unfold immLeftFactor
  have hmap : List.ofFn (fun i : Fin m => immMatrix K n (m + m) (Fin.castAdd m i)) =
      (List.ofFn (Fin.castAdd m : Fin m → Fin (m + m))).map (immMatrix K n (m + m)) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  have hnodup : (List.ofFn (Fin.castAdd m : Fin m → Fin (m + m))).Nodup :=
    List.nodup_ofFn.mpr (Fin.castAdd_injective m m)
  have hset : (List.ofFn (Fin.castAdd m : Fin m → Fin (m + m))).toFinset =
      midpointSet (m + m) := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, midpointSet,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      simp only [Fin.val_castAdd]
      omega
    · intro hx
      refine ⟨⟨x.val, by omega⟩, Fin.ext rfl⟩
  rw [← hset]
  exact isSetMultilinear_immMatrix_list_prod _ hnodup 0 k

/-- `immRightFactor K n m k` is set-multilinear on `(midpointSet (m + m))ᶜ`. -/
public theorem isSetMultilinear_immRightFactor (n m : ℕ) [NeZero n] (k : Fin n) :
    IsSetMultilinear (Prod.fst : Fin (m + m) × Fin n × Fin n → Fin (m + m))
      (midpointSet (m + m))ᶜ (immRightFactor K n m k) := by
  unfold immRightFactor
  have hmap : List.ofFn (fun i : Fin m => immMatrix K n (m + m) (Fin.natAdd m i)) =
      (List.ofFn (Fin.natAdd m : Fin m → Fin (m + m))).map (immMatrix K n (m + m)) := by
    rw [List.map_ofFn]
    rfl
  rw [hmap]
  have hnodup : (List.ofFn (Fin.natAdd m : Fin m → Fin (m + m))).Nodup :=
    List.nodup_ofFn.mpr (Fin.natAdd_injective m m)
  have hset : (List.ofFn (Fin.natAdd m : Fin m → Fin (m + m))).toFinset =
      (midpointSet (m + m))ᶜ := by
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn, Finset.mem_compl,
      midpointSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨i, rfl⟩
      simp only [Fin.val_natAdd]
      omega
    · intro hx
      refine ⟨⟨x.val - m, by omega⟩, Fin.ext ?_⟩
      simp only [Fin.val_natAdd]
      omega
  rw [← hset]
  exact isSetMultilinear_immMatrix_list_prod _ hnodup k 0

/-- `IMM_{n, 2m}` admits a midpoint `S`-decomposition of width `n`. -/
public theorem imm_hasMidpointDecomposition (n m : ℕ) [NeZero n] :
    HasSDecomposition (Prod.fst : Fin (m + m) × Fin n × Fin n → Fin (m + m))
      (midpointSet (m + m)) (imm K n (m + m)) n :=
  ⟨immLeftFactor K n m, immRightFactor K n m,
    isSetMultilinear_immLeftFactor n m, isSetMultilinear_immRightFactor n m,
    imm_midpoint_eq n m⟩

end IMMMidpoint

end Papers.lipics_mfcs_2026_69
