module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Schraven, Simone Warzel,
   "Fractional Quantum Hall States: Infinite Matrix Product Representation and its
   Implications", arXiv:2601.12165 (v1), https://arxiv.org/abs/2601.12165. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_12165.CylFockOperators

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring

/-!
# Local Observables, Selection Rules, and Word-Norm Estimates on Cylinder Fock Space

Formalization of creation/annihilation word operators `c_L^*`, `c_L`, single-orbital number
operators `n_x`, the local observable building blocks `𝒪_loc` (`LocalObs`), orbital support and
support distance `dist(supp A, supp B)`, normal-ordering of separated observables, occupation
selection rules, and operator-norm / number-operator bounds from Sections 1.4 and 4.3 of Severin
Schraven and Simone Warzel, *"Fractional Quantum Hall States: Infinite Matrix Product Representation
and its Implications"* (`arXiv:2601.12165v1`).

## Formalization Notes

None.
-/

public noncomputable section

namespace Papers.arxiv_2601_12165

open MeasureTheory Filter Set TopologicalSpace InnerProductSpace
open scoped Real ENNReal ComplexConjugate

/-! ### 1. Word Operators, Number Operators, Local Observables, Selection Rule & Norm Bounds -/

section WordsNumOpAndBounds

/-- Product of annihilation operators `c_{L_1} ⋯ c_{L_r}` on `CylFockCore q γ`. -/
def cylAnnihilList (q : ℕ) (γ : ℝ) [Fact (0 < γ)] : List ℕ → Module.End ℂ (CylFockCore q γ)
  | [] => 1
  | k :: L => cylAnnihil q γ k * cylAnnihilList q γ L

/-- Product of creation operators `c_{L_r}^* ⋯ c_{L_1}^*` on `CylFockCore q γ`. -/
def cylCreateList (q : ℕ) (γ : ℝ) [Fact (0 < γ)] : List ℕ → Module.End ℂ (CylFockCore q γ)
  | [] => 1
  | k :: L => cylCreateList q γ L * cylCreate q γ k

@[simp] theorem cylAnnihilList_nil (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    cylAnnihilList q γ [] = 1 := by rfl
@[simp] theorem cylAnnihilList_cons (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (L : List ℕ) :
    cylAnnihilList q γ (k :: L) = cylAnnihil q γ k * cylAnnihilList q γ L := by rfl
@[simp] theorem cylCreateList_nil (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    cylCreateList q γ [] = 1 := by rfl
@[simp] theorem cylCreateList_cons (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (k : ℕ) (L : List ℕ) :
    cylCreateList q γ (k :: L) = cylCreateList q γ L * cylCreate q γ k := by rfl

/-- Concatenation law for `cylAnnihilList`. -/
theorem cylAnnihilList_append (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (K L : List ℕ) :
    cylAnnihilList q γ (K ++ L) = cylAnnihilList q γ K * cylAnnihilList q γ L := by
  induction K with
  | nil => simp
  | cons k K ih => simp [ih, mul_assoc]

/-- Reversed concatenation law for `cylCreateList`. -/
theorem cylCreateList_append (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (L' K' : List ℕ) :
    cylCreateList q γ (L' ++ K') = cylCreateList q γ K' * cylCreateList q γ L' := by
  induction L' with
  | nil => simp
  | cons l L' ih => simp [ih, mul_assoc]

/-- Commuting a single annihilation operator `c_k` past a disjoint creation word `c_{L'}^*`. -/
theorem cylAnnihil_cylCreateList_of_notMem (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {k : ℕ} {L' : List ℕ}
    (hk : k ∉ L') (x : CylFockCore q γ) :
    cylAnnihil q γ k (cylCreateList q γ L' x) =
      ((-1 : ℂ) ^ (q * L'.length)) • cylCreateList q γ L' (cylAnnihil q γ k x) := by
  induction L' generalizing x with
  | nil => simp
  | cons l L' ih =>
    simp only [List.mem_cons, not_or] at hk
    obtain ⟨hkl, hkL⟩ := hk
    have hcomm : cylAnnihil q γ k (cylCreate q γ l x) =
        ((-1 : ℂ) ^ q) • cylCreate q γ l (cylAnnihil q γ k x) :=
      sub_eq_zero.mp (by simpa [hkl] using cylAnnihil_cylCreate_comm q γ k l x)
    simp only [cylCreateList_cons, mul_apply_eq_comp, List.length_cons]
    rw [ih hkL (cylCreate q γ l x), hcomm, map_smul, smul_smul, ← pow_add, mul_add, mul_one]

/-- Commuting an annihilation word `c_K` past a disjoint creation word `c_{L'}^*`. -/
theorem cylAnnihilList_cylCreateList_of_disjoint (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {K L' : List ℕ} (hdisj : ∀ k ∈ K, k ∉ L') (x : CylFockCore q γ) :
    cylAnnihilList q γ K (cylCreateList q γ L' x) =
      ((-1 : ℂ) ^ (q * (K.length * L'.length))) •
        cylCreateList q γ L' (cylAnnihilList q γ K x) := by
  induction K generalizing x with
  | nil => simp
  | cons k K ih =>
    have hk : k ∉ L' := hdisj k List.mem_cons_self
    have hK : ∀ y ∈ K, y ∉ L' := fun y hy ↦ hdisj y (List.mem_cons_of_mem k hy)
    simp only [cylAnnihilList_cons, mul_apply_eq_comp, List.length_cons]
    rw [ih hK x, map_smul, cylAnnihil_cylCreateList_of_notMem q γ hk, smul_smul, ← pow_add]
    congr 2; ring

/-- Adjoint relation between `cylCreateList` and `cylAnnihilList` on `CylFockCore`. -/
theorem inner_cylCreateList_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (L : List ℕ)
    (x y : CylFockCore q γ) :
    ⟪(cylCreateList q γ L x : CylFockSpace q γ), (y : CylFockSpace q γ)⟫_ℂ =
      ⟪(x : CylFockSpace q γ), (cylAnnihilList q γ L y : CylFockSpace q γ)⟫_ℂ := by
  induction L generalizing x y with
  | nil => simp
  | cons k L ih =>
    simp only [cylCreateList_cons, cylAnnihilList_cons, mul_apply_eq_comp]
    rw [ih (cylCreate q γ k x) y, inner_cylCreate_left]

/-- Adjoint relation between `cylAnnihilList` and `cylCreateList` on `CylFockCore`. -/
theorem inner_cylAnnihilList_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (L : List ℕ)
    (x y : CylFockCore q γ) :
    ⟪(cylAnnihilList q γ L x : CylFockSpace q γ), (y : CylFockSpace q γ)⟫_ℂ =
      ⟪(x : CylFockSpace q γ), (cylCreateList q γ L y : CylFockSpace q γ)⟫_ℂ := by
  rw [← inner_conj_symm, ← inner_cylCreateList_left, inner_conj_symm]

/-- Bounded single-orbital number operator `n_x = c_x^* c_x` on `CylSectorSpace q γ N`. -/
def cylSectorNumOp (q : ℕ) (γ : ℝ) [Fact (0 < γ)] :
    (N : ℕ) → ℕ → (CylSectorSpace q γ N →L[ℂ] CylSectorSpace q γ N)
  | 0, _ => 0
  | M + 1, x => cylSectorCreate q γ M x ∘L cylSectorAnnihil q γ M x

@[simp] theorem cylSectorNumOp_zero (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (x : ℕ) :
    cylSectorNumOp q γ 0 x = 0 := by rfl

@[simp] theorem cylSectorNumOp_succ (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (M x : ℕ) :
    cylSectorNumOp q γ (M + 1) x = cylSectorCreate q γ M x ∘L cylSectorAnnihil q γ M x := by rfl

/-- Symmetry of `cylSectorNumOp` with respect to the sector inner product. -/
theorem inner_cylSectorNumOp_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x : ℕ)
    (u v : CylSectorSpace q γ N) :
    ⟪cylSectorNumOp q γ N x u, v⟫_ℂ = ⟪u, cylSectorNumOp q γ N x v⟫_ℂ := by
  cases N with
  | zero => simp
  | succ M =>
    rw [cylSectorNumOp_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      inner_cylSectorCreate_left, inner_cylSectorAnnihil_left]

/-- Eigenvalue action of `cylSectorNumOp` on occupation basis states `Φ_λ`. -/
theorem cylSectorNumOp_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x : ℕ)
    (lam : SectorPart q N) :
    cylSectorNumOp q γ N x (cylSectorOrbital q γ N lam) =
      (lam.1.occ x : ℂ) • cylSectorOrbital q γ N lam := by
  cases N with
  | zero => have h0 : lam.1.occ x = 0 := by have := ordPartition_occ_le lam.1 x; omega
            simp [h0]
  | succ M =>
    rw [cylSectorNumOp_succ, ContinuousLinearMap.comp_apply, cylSectorAnnihil_orbital]
    by_cases hocc : 0 < lam.1.occ x
    · have hvalid : Odd q → (sectorPartErase q x lam).1.occ x = 0 := fun hq ↦ by
        have := occ_le_one_of_strictMono (lam.2 hq) x
        rw [sectorPartErase_val, ordPartErase_occ_self hocc]; omega
      have hins : sectorPartInsert q x (sectorPartErase q x lam) hvalid = lam :=
        SectorPart.ext (by
          rw [sectorPartInsert_val, sectorPartErase_val]
          exact ordPartInsert_ordPartErase hocc)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hocc h), map_smul,
        cylSectorCreate_orbital_of_valid q γ M x _ hvalid, hins, smul_smul,
        sectorPartErase_val, phase_sqrt_erase_insert q hocc]
    · have hk0 : lam.1.occ x = 0 := Nat.eq_zero_of_not_pos hocc
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hocc), map_zero, hk0]; simp

/-- Eigenvalue action of `(cylSectorNumOp q γ N x)^s` on occupation basis states `Φ_λ`. -/
theorem pow_cylSectorNumOp_orbital (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x s : ℕ)
    (lam : SectorPart q N) :
    (cylSectorNumOp q γ N x ^ s) (cylSectorOrbital q γ N lam) =
      ((lam.1.occ x : ℂ) ^ s) • cylSectorOrbital q γ N lam := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, cylSectorNumOp_orbital,
      smul_smul, ← pow_succ]

/-- Symmetry of `(cylSectorNumOp q γ N x)^s` with respect to the sector inner product. -/
theorem inner_pow_cylSectorNumOp_left (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x s : ℕ)
    (u v : CylSectorSpace q γ N) :
    ⟪(cylSectorNumOp q γ N x ^ s) u, v⟫_ℂ = ⟪u, (cylSectorNumOp q γ N x ^ s) v⟫_ℂ := by
  induction s generalizing u v with
  | zero => simp
  | succ s ih =>
    nth_rw 1 [pow_succ]; nth_rw 1 [pow_succ']
    rw [mul_apply_eq_comp, mul_apply_eq_comp, ih,
      inner_cylSectorNumOp_left]

/-- Hilbert-basis coordinates of `(cylSectorNumOp q γ N x)^s v`. -/
theorem repr_pow_cylSectorNumOp (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x s : ℕ)
    (v : CylSectorSpace q γ N) (lam : SectorPart q N) :
    (cylSectorBasis q γ N).repr ((cylSectorNumOp q γ N x ^ s) v) lam =
      (lam.1.occ x : ℂ) ^ s * (cylSectorBasis q γ N).repr v lam := by
  rw [HilbertBasis.repr_apply_apply, coe_cylSectorBasis, ← inner_pow_cylSectorNumOp_left,
    pow_cylSectorNumOp_orbital, inner_smul_left, map_pow, Complex.conj_natCast,
    ← coe_cylSectorBasis, ← HilbertBasis.repr_apply_apply]

private lemma sum_repr_norm_sq_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N : ℕ)
    (w : CylSectorSpace q γ N) (S : Finset (SectorPart q N)) :
    ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr w lam‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  rw [← (cylSectorBasis q γ N).repr.norm_map w]
  simpa [Real.rpow_two] using lp.sum_rpow_le_norm_rpow
    (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((cylSectorBasis q γ N).repr w) S

/-- Sector particle-number bound `‖n_x^s v‖ ≤ N^s ‖v‖` on `CylSectorSpace q γ N`. -/
theorem norm_pow_cylSectorNumOp_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x s : ℕ)
    (v : CylSectorSpace q γ N) :
    ‖(cylSectorNumOp q γ N x ^ s) v‖ ≤ (N : ℝ) ^ s * ‖v‖ := by
  rw [← (cylSectorBasis q γ N).repr.norm_map ((cylSectorNumOp q γ N x ^ s) v)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  refine lp.norm_le_of_forall_sum_le (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
    (by positivity) fun S ↦ ?_
  have hle : ∀ lam : SectorPart q N, ((lam.1.occ x : ℝ) ^ s) ^ 2 ≤ ((N : ℝ) ^ s) ^ 2 := fun lam ↦ by
    exact_mod_cast Nat.pow_le_pow_left (Nat.pow_le_pow_left (ordPartition_occ_le lam.1 x) s) 2
  have hsum : ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr ((cylSectorNumOp q γ N x ^ s) v) lam‖ ^ 2 ≤
      ((N : ℝ) ^ s) ^ 2 * ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr v lam‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun lam _ ↦ ?_
    rw [repr_pow_cylSectorNumOp, norm_mul, norm_pow, Complex.norm_natCast, mul_pow]
    exact mul_le_mul_of_nonneg_right (hle lam) (sq_nonneg _)
  simpa only [h2, Real.rpow_two, mul_pow] using
    hsum.trans (mul_le_mul_of_nonneg_left (sum_repr_norm_sq_le q γ N v S) (sq_nonneg _))

/-- Single-orbital number operator `n_x = c_x^* c_x` on `CylFockCore q γ`. -/
def cylNumOp (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (x : ℕ) : Module.End ℂ (CylFockCore q γ) :=
  cylCreate q γ x * cylAnnihil q γ x

theorem cylNumOp_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (x : ℕ) :
    cylNumOp q γ x = cylCreate q γ x * cylAnnihil q γ x := by rfl

@[simp] theorem cylNumOp_coreOfSector (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (N x : ℕ)
    (v : CylSectorSpace q γ N) :
    cylNumOp q γ x (coreOfSector q γ N v) = coreOfSector q γ N (cylSectorNumOp q γ N x v) := by
  rw [cylNumOp_def, mul_apply_eq_comp]; cases N <;> simp

/-- Action of `cylNumOp` on Slater core vectors `Φ_λ`. -/
theorem cylNumOp_cylSlaterCore (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (x : ℕ)
    (lam : OrdPartition N) :
    cylNumOp q γ x (cylSlaterCore q γ lam) = (lam.occ x : ℂ) • cylSlaterCore q γ lam := by
  by_cases hvalid : Odd q → StrictMono lam
  · let lamS : SectorPart q N := ⟨lam, hvalid⟩
    rw [← coreOfSector_cylSectorOrbital q γ N lamS, cylNumOp_coreOfSector,
      cylSectorNumOp_orbital, map_smul, coreOfSector_cylSectorOrbital]
  · push Not at hvalid
    rw [cylSlaterCore_eq_zero_of_not_strictMono γ hvalid.1 hvalid.2, map_zero, smul_zero]

/-- Local observable `O = c_L^* c_{L'} ∈ 𝒪_loc` with nonempty creation and annihilation lists. -/
@[ext] structure LocalObs where
  /-- Orbital list for the creation word `c_L^*`. -/
  createList : List ℕ
  /-- Orbital list for the annihilation word `c_{L'}`. -/
  annihilList : List ℕ
  /-- Nonemptiness of the creation word (`r ≥ 1`). -/
  createList_ne_nil : createList ≠ []
  /-- Nonemptiness of the annihilation word (`s ≥ 1`). -/
  annihilList_ne_nil : annihilList ≠ []

@[simp] theorem LocalObs.createList_mk (L L' : List ℕ) (h1 : L ≠ []) (h2 : L' ≠ []) :
    (LocalObs.mk L L' h1 h2).createList = L := by rfl

@[simp] theorem LocalObs.annihilList_mk (L L' : List ℕ) (h1 : L ≠ []) (h2 : L' ≠ []) :
    (LocalObs.mk L L' h1 h2).annihilList = L' := by rfl

/-- Total word length (multiset cardinality `|L| + |L'|`) of `O : LocalObs`. -/
def LocalObs.wordLen (O : LocalObs) : ℕ := O.createList.length + O.annihilList.length

theorem LocalObs.wordLen_def (O : LocalObs) :
    O.wordLen = O.createList.length + O.annihilList.length := by rfl

/-- Endomorphism on `CylFockCore q γ` for `O : LocalObs`. -/
def LocalObs.toEnd (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (O : LocalObs) :
    Module.End ℂ (CylFockCore q γ) :=
  cylCreateList q γ O.createList * cylAnnihilList q γ O.annihilList

theorem LocalObs.toEnd_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (O : LocalObs) :
    O.toEnd q γ = cylCreateList q γ O.createList * cylAnnihilList q γ O.annihilList := by rfl

/-- Finite orbital support `supp O` of `O : LocalObs`. -/
def LocalObs.supp (O : LocalObs) : Finset ℕ := O.createList.toFinset ∪ O.annihilList.toFinset

theorem LocalObs.supp_def (O : LocalObs) :
    O.supp = O.createList.toFinset ∪ O.annihilList.toFinset := by rfl

theorem LocalObs.supp_nonempty (O : LocalObs) : O.supp.Nonempty := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil O.createList O.createList_ne_nil
  exact ⟨x, Finset.mem_union_left _ (List.mem_toFinset.mpr hx)⟩

/-- Minimum orbital index in `O.supp`. -/
def LocalObs.minSupp (O : LocalObs) : ℕ := O.supp.min' O.supp_nonempty

/-- Maximum orbital index in `O.supp`. -/
def LocalObs.maxSupp (O : LocalObs) : ℕ := O.supp.max' O.supp_nonempty

theorem LocalObs.minSupp_def (O : LocalObs) : O.minSupp = O.supp.min' O.supp_nonempty := by rfl
theorem LocalObs.maxSupp_def (O : LocalObs) : O.maxSupp = O.supp.max' O.supp_nonempty := by rfl

theorem LocalObs.minSupp_le_maxSupp (O : LocalObs) : O.minSupp ≤ O.maxSupp :=
  Finset.min'_le _ _ (Finset.max'_mem O.supp O.supp_nonempty)

theorem LocalObs.minSupp_le_of_mem {O : LocalObs} {x : ℕ} (hx : x ∈ O.supp) : O.minSupp ≤ x :=
  Finset.min'_le _ _ hx

theorem LocalObs.le_maxSupp_of_mem {O : LocalObs} {x : ℕ} (hx : x ∈ O.supp) : x ≤ O.maxSupp :=
  Finset.le_max' _ _ hx

theorem LocalObs.minSupp_mem (O : LocalObs) : O.minSupp ∈ O.supp :=
  Finset.min'_mem O.supp O.supp_nonempty

theorem LocalObs.maxSupp_mem (O : LocalObs) : O.maxSupp ∈ O.supp :=
  Finset.max'_mem O.supp O.supp_nonempty

/-- Normal-ordered concatenation `(c_{B.L}^* c_{A.L}^*) (c_{A.L'} c_{B.L'})` in `LocalObs`. -/
def LocalObs.normalProd (A B : LocalObs) : LocalObs where
  createList := B.createList ++ A.createList
  annihilList := A.annihilList ++ B.annihilList
  createList_ne_nil := List.append_ne_nil_of_left_ne_nil B.createList_ne_nil _
  annihilList_ne_nil := List.append_ne_nil_of_left_ne_nil A.annihilList_ne_nil _

@[simp] theorem LocalObs.supp_normalProd (A B : LocalObs) :
    (A.normalProd B).supp = A.supp ∪ B.supp := by
  ext x; simp [LocalObs.normalProd, LocalObs.supp_def]; tauto

@[simp] theorem LocalObs.wordLen_normalProd (A B : LocalObs) :
    (A.normalProd B).wordLen = A.wordLen + B.wordLen := by
  simp [LocalObs.normalProd, LocalObs.wordLen_def]; omega

/-- Support distance `dist(supp A, supp B) = min { |x - y| : x ∈ supp A, y ∈ supp B }`
(`FQHS_as_MPS_Arxiv.tex`, line 539). -/
def obsDist (A B : LocalObs) : ℕ :=
  (A.supp ×ˢ B.supp).inf' (A.supp_nonempty.product B.supp_nonempty)
    (fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ)))

theorem obsDist_def (A B : LocalObs) :
    obsDist A B = (A.supp ×ˢ B.supp).inf' (A.supp_nonempty.product B.supp_nonempty)
      (fun p ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) := by rfl

/-- When `max supp A < min supp B`, `obsDist A B = min supp B - max supp A`. -/
theorem obsDist_eq_sub_of_maxSupp_lt_minSupp {A B : LocalObs} (h : A.maxSupp < B.minSupp) :
    obsDist A B = B.minSupp - A.maxSupp := by
  refine le_antisymm ?_ ?_
  · have hmem : (A.maxSupp, B.minSupp) ∈ A.supp ×ˢ B.supp :=
      Finset.mem_product.mpr ⟨A.maxSupp_mem, B.minSupp_mem⟩
    have hle := Finset.inf'_le (f := fun p : ℕ × ℕ ↦ Int.natAbs ((p.1 : ℤ) - (p.2 : ℤ))) hmem
    have heq : Int.natAbs ((A.maxSupp : ℤ) - (B.minSupp : ℤ)) = B.minSupp - A.maxSupp := by omega
    exact heq ▸ hle
  · refine Finset.le_inf' _ _ fun p hp ↦ ?_
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    have hx' := A.le_maxSupp_of_mem hx
    have hy' := B.minSupp_le_of_mem hy
    omega

/-- When `max supp A < min supp B`, the operator product `A B` equals `± (A.normalProd B)`. -/
theorem LocalObs.toEnd_mul_of_maxSupp_lt_minSupp (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    {A B : LocalObs} (h : A.maxSupp < B.minSupp) :
    A.toEnd q γ * B.toEnd q γ =
      ((-1 : ℂ) ^ (q * (A.annihilList.length * B.createList.length))) •
        (A.normalProd B).toEnd q γ := by
  have hdisj : ∀ k ∈ A.annihilList, k ∉ B.createList := fun k hk hl ↦ by
    have hk' := A.le_maxSupp_of_mem (Finset.mem_union_right _ (List.mem_toFinset.mpr hk))
    have hl' := B.minSupp_le_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr hl))
    omega
  refine LinearMap.ext fun x ↦ ?_
  simp only [LocalObs.toEnd_def, LocalObs.normalProd, mul_apply_eq_comp, LinearMap.smul_apply,
    cylCreateList_append, cylAnnihilList_append]
  rw [cylAnnihilList_cylCreateList_of_disjoint q γ hdisj (cylAnnihilList q γ B.annihilList x),
    map_smul]

/-- Normalized expectation value `⟨ψ, E ψ⟩ / ‖ψ‖²` of an endomorphism `E` on `CylFockCore`. -/
def endExpectation (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (E : Module.End ℂ (CylFockCore q γ)) (psi : CylSectorSpace q γ N) : ℂ :=
  ⟪(coreOfSector q γ N psi : CylFockSpace q γ),
      (E (coreOfSector q γ N psi) : CylFockSpace q γ)⟫_ℂ / ((‖psi‖ ^ 2 : ℝ) : ℂ)

theorem endExpectation_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ}
    (E : Module.End ℂ (CylFockCore q γ)) (psi : CylSectorSpace q γ N) :
    endExpectation q γ E psi =
      ⟪(coreOfSector q γ N psi : CylFockSpace q γ),
          (E (coreOfSector q γ N psi) : CylFockSpace q γ)⟫_ℂ / ((‖psi‖ ^ 2 : ℝ) : ℂ) := by rfl

/-- Normalized expectation value `⟨ψ, O ψ⟩ / ‖ψ‖²` of `O : LocalObs` in `ψ`. -/
def obsExpectation (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (O : LocalObs)
    (psi : CylSectorSpace q γ N) : ℂ :=
  endExpectation q γ (O.toEnd q γ) psi

theorem obsExpectation_def (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {N : ℕ} (O : LocalObs)
    (psi : CylSectorSpace q γ N) :
    obsExpectation q γ O psi =
      ⟪(coreOfSector q γ N psi : CylFockSpace q γ),
          (O.toEnd q γ (coreOfSector q γ N psi) : CylFockSpace q γ)⟫_ℂ /
        ((‖psi‖ ^ 2 : ℝ) : ℂ) := by rfl

private lemma ordPartition_cast_occ {m n : ℕ} (h : m = n) (lam : OrdPartition m) (k : ℕ) :
    (lam.cast h).occ k = lam.occ k := by subst h; rfl

private lemma cylSlaterCore_cast (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {m n : ℕ} (h : m = n)
    (lam : OrdPartition m) : cylSlaterCore q γ (lam.cast h) = cylSlaterCore q γ lam := by
  subst h; rfl

private lemma cylSlaterFock_cast (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {m n : ℕ} (h : m = n)
    (lam : OrdPartition m) : cylSlaterFock q γ (lam.cast h) = cylSlaterFock q γ lam := by
  subst h; rfl

private lemma list_map_prod_le {L : List ℕ} {f g : ℕ → ℝ}
    (h : ∀ z ∈ L, 0 ≤ f z ∧ f z ≤ g z) : (L.map f).prod ≤ (L.map g).prod := by
  induction L with
  | nil => simp
  | cons z Z ih =>
    simp only [List.map_cons, List.prod_cons]; have hz := h z List.mem_cons_self
    have hnon : 0 ≤ (Z.map f).prod := List.prod_nonneg fun x hx ↦ by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx; exact (h w (List.mem_cons_of_mem z hw)).1
    exact mul_le_mul hz.2 (ih fun w hw ↦ h w (List.mem_cons_of_mem z hw)) hnon (hz.1.trans hz.2)

/-- Action of `cylAnnihilList` on a Slater core state `Φ_λ`, tracking occupation counts. -/
theorem cylAnnihilList_cylSlaterCore_spec (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (Y : List ℕ) :
    ∀ {N : ℕ} (lam : OrdPartition N),
      cylAnnihilList q γ Y (cylSlaterCore q γ lam) = 0 ∨
        ∃ (_ : Y.length ≤ N) (c : ℂ) (nu : OrdPartition (N - Y.length)),
          (∀ k : ℕ, Y.count k ≤ lam.occ k ∧ nu.occ k = lam.occ k - Y.count k) ∧
          ‖c‖ ^ 2 ≤ (Y.map fun z ↦ (lam.occ z : ℝ)).prod ∧
          cylAnnihilList q γ Y (cylSlaterCore q γ lam) = c • cylSlaterCore q γ nu := by
  induction Y with
  | nil =>
    intro N lam
    exact Or.inr ⟨Nat.zero_le N, 1, lam.cast (Nat.sub_zero N).symm,
      fun k ↦ by simp [ordPartition_cast_occ], by simp, by simp [cylSlaterCore_cast]⟩
  | cons y Y ih =>
    intro N lam
    rcases ih lam with h0 | ⟨hYN, c', nu', hocc', hnorm', heq'⟩
    · left; simp [h0]
    · by_cases hvalid : Odd q → StrictMono nu'
      · cases hm : N - Y.length with
        | zero =>
          left; rw [cylAnnihilList_cons, mul_apply_eq_comp, heq', map_smul,
            ← cylSlaterCore_cast q γ hm nu', cylSlaterCore_def, cylAnnihil_coreOfSector_zero,
            smul_zero]
        | succ M =>
          let nuM : SectorPart q (M + 1) :=
            ⟨nu'.cast hm, fun hq _ _ hij ↦ hvalid hq (Fin.lt_def.mpr hij)⟩
          have hcore : cylSlaterCore q γ nu' =
              coreOfSector q γ (M + 1) (cylSectorOrbital q γ (M + 1) nuM) := by
            rw [coreOfSector_cylSectorOrbital, show nuM.1 = nu'.cast hm from rfl,
              cylSlaterCore_cast]
          rw [cylAnnihilList_cons, mul_apply_eq_comp, heq', map_smul, hcore,
            cylAnnihil_coreOfSector_succ, cylSectorAnnihil_orbital]
          by_cases hpos : 0 < nuM.1.occ y
          · right
            have hocc_nu' : nuM.1.occ y = nu'.occ y := ordPartition_cast_occ hm nu' y
            have hsub : N - (y :: Y).length = M := by simp only [List.length_cons]; omega
            let a : ℂ := (-1 : ℂ) ^ (q * ltCount y nuM.1) * (Real.sqrt (nuM.1.occ y : ℝ) : ℂ)
            refine ⟨by simp only [List.length_cons]; omega, c' * a,
              (ordPartErase y nuM.1).cast hsub.symm, fun k ↦ ?_, ?_, ?_⟩
            · have hk' := hocc' k; rw [ordPartition_cast_occ]
              by_cases hky : k = y
              · subst hky; rw [ordPartErase_occ_self hpos, hocc_nu', List.count_cons_self]
                rw [hocc_nu', hk'.2] at hpos; exact ⟨by omega, by omega⟩
              · rw [ordPartErase_occ_ne hpos hky, show nuM.1.occ k = nu'.occ k from
                  ordPartition_cast_occ hm nu' k, List.count_cons_of_ne (Ne.symm hky)]; exact hk'
            · have ha_sq : ‖a‖ ^ 2 = (nuM.1.occ y : ℝ) := by
                dsimp [a]; rw [norm_mul, show ‖(-1 : ℂ) ^ (q * ltCount y nuM.1)‖ = 1 by simp,
                  one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
                  Real.sq_sqrt (Nat.cast_nonneg _)]
              have hle_lam : (nuM.1.occ y : ℝ) ≤ (lam.occ y : ℝ) := by
                rw [hocc_nu', (hocc' y).2]; exact_mod_cast Nat.sub_le _ _
              rw [List.map_cons, List.prod_cons, norm_mul, mul_pow, ha_sq, mul_comm (lam.occ y : ℝ)]
              exact mul_le_mul hnorm' hle_lam (by positivity) (List.prod_nonneg (by simp))
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h), map_smul, smul_smul,
                coreOfSector_cylSectorOrbital, sectorPartErase_val, cylSlaterCore_cast]
          · left; simp [hpos]
      · push Not at hvalid; left
        rw [cylAnnihilList_cons, mul_apply_eq_comp, heq',
          cylSlaterCore_eq_zero_of_not_strictMono γ hvalid.1 hvalid.2, smul_zero, map_zero]

/-- Action of `cylCreate` on a Slater core state `Φ_ν`. -/
theorem cylCreate_cylSlaterCore (q : ℕ) (γ : ℝ) [Fact (0 < γ)] {M : ℕ} (x : ℕ)
    (nu : OrdPartition M) :
    cylCreate q γ x (cylSlaterCore q γ nu) =
      ((-1 : ℂ) ^ (q * ltCount x nu) * (Real.sqrt (nu.occ x + 1 : ℝ) : ℂ)) •
        cylSlaterCore q γ (ordPartInsert x nu) := by
  rw [cylSlaterCore_def, cylCreate_coreOfSector, cylSectorCreate_fromOrd, map_smul,
    coreOfSector_cylSectorFromOrd]

/-- Action of `cylCreateList` on a Slater core state `Φ_ν`, tracking occupation counts. -/
theorem cylCreateList_cylSlaterCore_spec (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X : List ℕ) :
    ∀ {M : ℕ} (nu : OrdPartition M), ∃ (c : ℂ) (eta : OrdPartition (M + X.length)),
      (∀ k : ℕ, eta.occ k = nu.occ k + X.count k) ∧
      ‖c‖ ^ 2 ≤ (X.map fun z ↦ (nu.occ z + X.length : ℝ)).prod ∧
      cylCreateList q γ X (cylSlaterCore q γ nu) = c • cylSlaterCore q γ eta := by
  induction X with
  | nil =>
    intro M nu
    exact ⟨1, nu.cast (Nat.add_zero M).symm, fun k ↦ by simp [ordPartition_cast_occ],
      by simp, by simp [cylSlaterCore_cast]⟩
  | cons x X ih =>
    intro M nu
    let a : ℂ := (-1 : ℂ) ^ (q * ltCount x nu) * (Real.sqrt (nu.occ x + 1 : ℝ) : ℂ)
    obtain ⟨c', eta', hocc', hnorm', heq'⟩ := ih (ordPartInsert x nu)
    have hadd : (M + 1) + X.length = M + (x :: X).length := by
      simp only [List.length_cons]; omega
    refine ⟨a * c', eta'.cast hadd, fun k ↦ ?_, ?_, ?_⟩
    · rw [ordPartition_cast_occ, hocc' k]
      by_cases hkx : k = x
      · subst hkx; rw [ordPartInsert_occ_self, List.count_cons_self]; omega
      · rw [ordPartInsert_occ_ne nu hkx, List.count_cons_of_ne (Ne.symm hkx)]
    · have ha_sq : ‖a‖ ^ 2 = (nu.occ x + 1 : ℝ) := by
        dsimp [a]; rw [norm_mul, show ‖(-1 : ℂ) ^ (q * ltCount x nu)‖ = 1 by simp, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
      have h1 : ‖a‖ ^ 2 ≤ (nu.occ x + (x :: X).length : ℝ) := by
        rw [ha_sq, List.length_cons, Nat.cast_add, Nat.cast_one]; linarith
      have h2 := list_map_prod_le (L := X)
          (f := fun z ↦ ((ordPartInsert x nu).occ z + X.length : ℝ))
          (g := fun z ↦ (nu.occ z + (x :: X).length : ℝ)) fun z _ ↦ ⟨by positivity, by
        have hl : (ordPartInsert x nu).occ z ≤ nu.occ z + 1 := by
          by_cases hzx : z = x
          · subst hzx; rw [ordPartInsert_occ_self]
          · rw [ordPartInsert_occ_ne nu hzx]; omega
        simp only [List.length_cons]
        exact_mod_cast
          (by omega : (ordPartInsert x nu).occ z + X.length ≤ nu.occ z + (X.length + 1))⟩
      rw [List.map_cons, List.prod_cons, norm_mul, mul_pow]
      exact mul_le_mul h1 (hnorm'.trans h2) (by positivity) (by positivity)
    · rw [cylCreateList_cons, mul_apply_eq_comp, cylCreate_cylSlaterCore, map_smul, heq',
        smul_smul, cylSlaterCore_cast]

/-- Occupation selection rule (`mu = (lam \ Y) ∪ X`) for nonvanishing word matrix elements
`⟨Φ_μ, c_X^* c_Y Φ_λ⟩ ≠ 0`. -/
theorem inner_cylSlaterFock_word_ne_zero {q : ℕ} (γ : ℝ) [Fact (0 < γ)] {M N : ℕ}
    {mu : OrdPartition M} {lam : OrdPartition N} {X Y : List ℕ}
    (h : ⟪cylSlaterFock q γ mu,
        ((cylCreateList q γ X * cylAnnihilList q γ Y) (cylSlaterCore q γ lam) :
          CylFockSpace q γ)⟫_ℂ ≠ 0) :
    (M + Y.length = N + X.length) ∧
      (∀ k : ℕ, Y.count k ≤ lam.occ k ∧ mu.occ k = lam.occ k - Y.count k + X.count k) ∧
      (Odd q → StrictMono mu ∧ StrictMono lam) := by
  have hstrict_lam : Odd q → StrictMono lam := fun hq ↦ by
    by_contra hnsm; simp [cylSlaterCore_eq_zero_of_not_strictMono γ hq hnsm] at h
  rw [mul_apply_eq_comp] at h
  rcases cylAnnihilList_cylSlaterCore_spec q γ Y lam with h0 | ⟨hYN, c₁, nu, hocc_nu, _, heq_nu⟩
  · exfalso; simp [h0] at h
  · obtain ⟨c₂, eta, hocc_eta, _, heq_eta⟩ := cylCreateList_cylSlaterCore_spec q γ X nu
    rw [heq_nu, map_smul, heq_eta, smul_smul, Submodule.coe_smul, coe_cylSlaterCore,
      inner_smul_right] at h
    have hne_inn : ⟪cylSlaterFock q γ mu, cylSlaterFock q γ eta⟫_ℂ ≠ 0 := fun h0 ↦ h (by simp [h0])
    have hstrict_mu : Odd q → StrictMono mu := fun hq ↦ by
      by_contra hnsm
      exact hne_inn (by rw [cylSlaterFock_eq_zero_of_not_strictMono γ hq hnsm, inner_zero_left])
    have hstrict_eta : Odd q → StrictMono eta := fun hq ↦ by
      by_contra hnsm
      exact hne_inn (by rw [cylSlaterFock_eq_zero_of_not_strictMono γ hq hnsm, inner_zero_right])
    have hMN : M = N - Y.length + X.length := by
      by_contra hne; exact hne_inn (inner_cylSlaterFock_of_ne q γ hne mu eta)
    let muS : SectorPart q M := ⟨mu, hstrict_mu⟩
    let etaS : SectorPart q M :=
      ⟨eta.cast hMN.symm, fun hq _ _ hij ↦ hstrict_eta hq (Fin.lt_def.mpr hij)⟩
    have hinner_same : ⟪cylSlaterFock q γ muS.1, cylSlaterFock q γ etaS.1⟫_ℂ ≠ 0 := by
      rwa [show etaS.1 = eta.cast hMN.symm from rfl, cylSlaterFock_cast]
    rw [inner_cylSlaterFock_same] at hinner_same
    have heq_part : muS = etaS := by
      by_contra hne; exact hinner_same (ite_eq_right_iff.mpr fun h' ↦ absurd h' hne)
    refine ⟨by omega, fun k ↦ ?_, fun hq ↦ ⟨hstrict_mu hq, hstrict_lam hq⟩⟩
    have hmu_occ : mu.occ k = eta.occ k := by
      simpa [muS, etaS, ordPartition_cast_occ] using
        congrArg (fun p : SectorPart q M ↦ p.1.occ k) heq_part
    exact ⟨(hocc_nu k).1, by rw [hmu_occ, hocc_eta k, (hocc_nu k).2]⟩

private lemma exists_clm_cylAnnihilList (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (Y : List ℕ) :
    ∀ N : ℕ, ∃ (M : ℕ) (T : CylSectorSpace q γ N →L[ℂ] CylSectorSpace q γ M),
      (∀ v, cylAnnihilList q γ Y (coreOfSector q γ N v) = coreOfSector q γ M (T v)) ∧
      (Odd q → ∀ v, ‖T v‖ ≤ ‖v‖) := by
  induction Y with
  | nil => intro N; exact ⟨N, ContinuousLinearMap.id ℂ _, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | cons y Y ih =>
    intro N; obtain ⟨M, T, hT, hodd⟩ := ih N
    cases M with
    | zero =>
      refine ⟨0, 0, fun v ↦ ?_, fun _ v ↦ by simp⟩
      rw [cylAnnihilList_cons, mul_apply_eq_comp, hT, cylAnnihil_coreOfSector_zero,
        zero_apply, map_zero]
    | succ M =>
      refine ⟨M, cylSectorAnnihil q γ M y ∘L T, fun v ↦ ?_, fun hq v ↦ ?_⟩
      · rw [cylAnnihilList_cons, mul_apply_eq_comp, hT, cylAnnihil_coreOfSector_succ]; rfl
      · rw [ContinuousLinearMap.comp_apply]
        exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul
          (norm_cylSectorAnnihil_le_of_odd hq γ M y) (hodd hq v)
          (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

private lemma exists_clm_cylCreateList (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X : List ℕ) :
    ∀ M : ℕ, ∃ (K : ℕ) (S : CylSectorSpace q γ M →L[ℂ] CylSectorSpace q γ K),
      (∀ w, cylCreateList q γ X (coreOfSector q γ M w) = coreOfSector q γ K (S w)) ∧
      (Odd q → ∀ w, ‖S w‖ ≤ ‖w‖) := by
  induction X with
  | nil => intro M; exact ⟨M, ContinuousLinearMap.id ℂ _, fun _ ↦ rfl, fun _ _ ↦ le_rfl⟩
  | cons x X ih =>
    intro M; obtain ⟨K, S, hS, hodd⟩ := ih (M + 1)
    refine ⟨K, S ∘L cylSectorCreate q γ M x, fun w ↦ ?_, fun hq w ↦ ?_⟩
    · rw [cylCreateList_cons, mul_apply_eq_comp, cylCreate_coreOfSector, hS]; rfl
    · rw [ContinuousLinearMap.comp_apply]
      exact (hodd hq _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
        ((mul_le_mul_of_nonneg_right (norm_cylSectorCreate_le_of_odd hq γ M x)
          (norm_nonneg _)).trans_eq (one_mul _)))

/-- Realization of `c_X^* c_Y` restricted to `CylSectorSpace q γ N` as a bounded linear map into
`CylFockSpace q γ`. -/
theorem exists_clm_cylWord (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X Y : List ℕ) (N : ℕ) :
    ∃ W : CylSectorSpace q γ N →L[ℂ] CylFockSpace q γ,
      (∀ v, ((cylCreateList q γ X * cylAnnihilList q γ Y) (coreOfSector q γ N v) :
        CylFockSpace q γ) = W v) ∧ (Odd q → ∀ v, ‖W v‖ ≤ ‖v‖) := by
  obtain ⟨M, T, hT, hoddT⟩ := exists_clm_cylAnnihilList q γ Y N
  obtain ⟨K, S, hS, hoddS⟩ := exists_clm_cylCreateList q γ X M
  refine ⟨(cylFockOfSector q γ K).toContinuousLinearMap ∘L S ∘L T, fun v ↦ ?_, fun hq v ↦ ?_⟩
  · rw [mul_apply_eq_comp, hT, hS, coe_coreOfSector]; rfl
  · simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometry.norm_map]; exact (hoddS hq _).trans (hoddT hq v)

/-- Fermionic contraction bound `‖c_X^* c_Y v‖ ≤ ‖v‖` when `q` is odd. -/
theorem norm_cylCreateList_annihilList_coreOfSector_le_of_odd {q : ℕ} (hq : Odd q) (γ : ℝ)
    [Fact (0 < γ)] (X Y : List ℕ) (N : ℕ) (v : CylSectorSpace q γ N) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y) (coreOfSector q γ N v) :
      CylFockSpace q γ)‖ ≤ ‖v‖ := by
  obtain ⟨W, hW, hodd⟩ := exists_clm_cylWord q γ X Y N; rw [hW]; exact hodd hq v

private lemma cylWord_orbital_ortho (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X Y : List ℕ) (N : ℕ)
    {lam₁ lam₂ : SectorPart q N} (hne : lam₁ ≠ lam₂) :
    ⟪((cylCreateList q γ X * cylAnnihilList q γ Y) (cylSlaterCore q γ lam₁.1) :
        CylFockSpace q γ),
      ((cylCreateList q γ X * cylAnnihilList q γ Y) (cylSlaterCore q γ lam₂.1) :
        CylFockSpace q γ)⟫_ℂ = 0 := by
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  rcases cylAnnihilList_cylSlaterCore_spec q γ Y lam₁.1 with h0 | ⟨_, c₁, nu₁, hocc₁, _, h1⟩
  · simp [h0]
  · rcases cylAnnihilList_cylSlaterCore_spec q γ Y lam₂.1 with h0' | ⟨_, c₂, nu₂, hocc₂, _, h2⟩
    · simp [h0']
    · obtain ⟨d₁, eta₁, heta₁, _, g1⟩ := cylCreateList_cylSlaterCore_spec q γ X nu₁
      obtain ⟨d₂, eta₂, heta₂, _, g2⟩ := cylCreateList_cylSlaterCore_spec q γ X nu₂
      rw [h1, h2, map_smul, map_smul, g1, g2, smul_smul, smul_smul, Submodule.coe_smul,
        Submodule.coe_smul, coe_cylSlaterCore, coe_cylSlaterCore, inner_smul_left, inner_smul_right]
      by_cases hs₁ : Odd q → StrictMono eta₁
      · by_cases hs₂ : Odd q → StrictMono eta₂
        · have hneq_eta : eta₁ ≠ eta₂ := fun h ↦ hne <| SectorPart.ext <|
            ordPartition_eq_of_occ_eq fun k ↦ by
              have hk := congrArg (·.occ k) h
              rw [heta₁ k, heta₂ k, (hocc₁ k).2, (hocc₂ k).2] at hk
              have := (hocc₁ k).1; have := (hocc₂ k).1; omega
          let e₁ : SectorPart q (N - Y.length + X.length) := ⟨eta₁, hs₁⟩
          let e₂ : SectorPart q (N - Y.length + X.length) := ⟨eta₂, hs₂⟩
          have hne' : e₁ ≠ e₂ := fun h ↦ hneq_eta (congrArg Subtype.val h)
          have heta_orth : ⟪cylSlaterFock q γ e₁.1, cylSlaterFock q γ e₂.1⟫_ℂ = 0 := by
            rw [inner_cylSlaterFock_same, ite_eq_right_iff.mpr fun h ↦ absurd h hne']
          rw [show eta₁ = e₁.1 from rfl, show eta₂ = e₂.1 from rfl, heta_orth, mul_zero, mul_zero]
        · push Not at hs₂
          rw [cylSlaterFock_eq_zero_of_not_strictMono γ hs₂.1 hs₂.2, inner_zero_right,
            mul_zero, mul_zero]
      · push Not at hs₁
        rw [cylSlaterFock_eq_zero_of_not_strictMono γ hs₁.1 hs₁.2, inner_zero_left,
          mul_zero, mul_zero]

private lemma cylWord_orbital_norm_sq_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X Y : List ℕ)
    (N : ℕ) (lam : SectorPart q N) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y) (cylSlaterCore q γ lam.1) :
      CylFockSpace q γ)‖ ^ 2 ≤
      ((X.length + 1 : ℝ) ^ X.length * 2 ^ (X.length + Y.length)) *
        (1 + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * (X.length + Y.length))) := by
  rw [mul_apply_eq_comp]
  rcases cylAnnihilList_cylSlaterCore_spec q γ Y lam.1 with h0 | ⟨_, c₁, nu, hocc_nu, hc₁, heq_nu⟩
  · simp only [h0, map_zero, ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]; positivity
  · obtain ⟨c₂, eta, _, hc₂, heq_eta⟩ := cylCreateList_cylSlaterCore_spec q γ X nu
    rw [heq_nu, map_smul, heq_eta, smul_smul, Submodule.coe_smul, coe_cylSlaterCore,
      norm_smul, mul_pow]
    have heta_norm : ‖cylSlaterFock q γ eta‖ ^ 2 ≤ 1 := by
      by_cases hse : Odd q → StrictMono eta
      · let eS : SectorPart q (N - Y.length + X.length) := ⟨eta, hse⟩
        have h1 : cylSlaterFock q γ eta = cylFockOfSector q γ _ (cylSectorOrbital q γ _ eS) := by
          rw [cylSlaterFock_def, show eta = eS.1 from rfl, cylSectorFromOrd_of_sectorPart]
        rw [h1, LinearIsometry.norm_map,
          (orthonormal_cylSectorOrbital q γ _).norm_eq_one eS, one_pow]
      · push Not at hse; rw [cylSlaterFock_eq_zero_of_not_strictMono γ hse.1 hse.2]; simp
    have hc2' : ‖c₂‖ ^ 2 ≤ (X.map fun z ↦ (lam.1.occ z + X.length : ℝ)).prod :=
      hc₂.trans <| list_map_prod_le fun z _ ↦ ⟨by positivity, by
        exact_mod_cast Nat.add_le_add_right ((hocc_nu z).2 ▸ Nat.sub_le _ _) X.length⟩
    have hc_prod : ‖c₁ * c₂‖ ^ 2 * ‖cylSlaterFock q γ eta‖ ^ 2 ≤
        (X.map fun z ↦ (lam.1.occ z + X.length : ℝ)).prod *
          (Y.map fun z ↦ (lam.1.occ z : ℝ)).prod := by
      rw [norm_mul, mul_pow]
      calc ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * ‖cylSlaterFock q γ eta‖ ^ 2
          ≤ ‖c₁‖ ^ 2 * ‖c₂‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left heta_norm (by positivity)
        _ ≤ (Y.map fun z ↦ (lam.1.occ z : ℝ)).prod *
              (X.map fun z ↦ (lam.1.occ z + X.length : ℝ)).prod := by
            rw [mul_one]; exact mul_le_mul hc₁ hc2' (by positivity) (List.prod_nonneg (by simp))
        _ = _ := mul_comm _ _
    refine hc_prod.trans ?_
    by_cases hk0 : X.length + Y.length = 0
    · obtain ⟨rfl, rfl⟩ : X = [] ∧ Y = [] := ⟨List.length_eq_zero_iff.mp (by omega),
        List.length_eq_zero_iff.mp (by omega)⟩
      simp
    · have hne_supp : (X ++ Y).toFinset.Nonempty := by
        obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil (X ++ Y) fun h ↦ by
          obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h; exact hk0 rfl
        exact ⟨z, List.mem_toFinset.mpr hz⟩
      let M_occ : ℕ := (X ++ Y).toFinset.sup lam.1.occ
      obtain ⟨z₀, hz₀, hM_eq⟩ := Finset.exists_mem_eq_sup _ hne_supp lam.1.occ
      have hM_le : ∀ z ∈ X ++ Y, lam.1.occ z ≤ max M_occ 1 := fun z hz ↦
        (Finset.le_sup (f := lam.1.occ) (List.mem_toFinset.mpr hz)).trans (le_max_left _ _)
      let M1 : ℝ := ((max M_occ 1 : ℕ) : ℝ)
      have hM1_ge : (1 : ℝ) ≤ M1 := by dsimp only [M1]; exact_mod_cast le_max_right M_occ 1
      have hX_prod : (X.map fun z ↦ (lam.1.occ z + X.length : ℝ)).prod ≤
          ((X.length + 1 : ℝ) * M1) ^ X.length :=
        (list_map_prod_le (g := fun _ ↦ (X.length + 1 : ℝ) * M1) fun z hz ↦ ⟨by positivity, by
          have hzm : (lam.1.occ z : ℝ) ≤ M1 := by
            dsimp only [M1]; exact_mod_cast hM_le z (List.mem_append_left Y hz)
          nlinarith⟩).trans_eq (by rw [List.map_const', List.prod_replicate])
      have hY_prod : (Y.map fun z ↦ (lam.1.occ z : ℝ)).prod ≤ M1 ^ Y.length :=
        (list_map_prod_le (g := fun _ ↦ M1) fun z hz ↦ ⟨by positivity, by
          dsimp only [M1]; exact_mod_cast hM_le z (List.mem_append_right X hz)⟩).trans_eq
          (by rw [List.map_const', List.prod_replicate])
      have hpow_le : M1 ^ (X.length + Y.length) ≤
          1 + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * (X.length + Y.length)) := by
        rcases Nat.eq_zero_or_pos M_occ with hM0 | hMpos
        · simp only [M1, hM0, Nat.max_eq_right (Nat.zero_le 1), Nat.cast_one, one_pow]
          exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ by positivity)
        · have h1z : (1 : ℝ) ≤ lam.1.occ z₀ := by exact_mod_cast (hM_eq ▸ hMpos : 0 < lam.1.occ z₀)
          have hsq := pow_le_pow_right₀ h1z
            (by omega : X.length + Y.length ≤ 2 * (X.length + Y.length))
          have hsum_ge := Finset.single_le_sum
            (f := fun z ↦ (lam.1.occ z : ℝ) ^ (2 * (X.length + Y.length)))
            (fun _ _ ↦ by positivity) hz₀
          have hM1_eq : M1 = lam.1.occ z₀ := by
            simp only [M1, Nat.max_eq_left hMpos]; exact congrArg Nat.cast hM_eq
          rw [hM1_eq]; linarith
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (X.length + Y.length) := one_le_pow₀ (by norm_num)
      calc _ ≤ ((X.length + 1 : ℝ) * M1) ^ X.length * M1 ^ Y.length :=
            mul_le_mul hX_prod hY_prod (List.prod_nonneg (by simp)) (by positivity)
        _ = (X.length + 1 : ℝ) ^ X.length * 1 * M1 ^ (X.length + Y.length) := by
            rw [mul_pow, pow_add]; ring
        _ ≤ (X.length + 1 : ℝ) ^ X.length * 2 ^ (X.length + Y.length) *
              (1 + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * (X.length + Y.length))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left h2pow (by positivity)) hpow_le
              (by positivity) (by positivity)

/-- Pythagorean theorem for pairwise orthogonal finite sums in a complex inner product space. -/
theorem norm_sq_sum_of_orthogonal {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (s : Finset ι) (f : ι → E)
    (horth : ∀ i j, i ≠ j → ⟪f i, f j⟫_ℂ = 0) :
    ‖∑ i ∈ s, f i‖ ^ 2 = ∑ i ∈ s, ‖f i‖ ^ 2 := by
  classical
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner]
  simp_rw [inner_sum]
  rw [Finset.sum_congr rfl fun i hi ↦ Finset.sum_eq_single i (fun j _ hji ↦ horth i j hji.symm)
    (fun h ↦ absurd hi h), map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (f i)).symm

private lemma cylWord_finset_sum_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (X Y : List ℕ) (N : ℕ)
    (W : CylSectorSpace q γ N →L[ℂ] CylFockSpace q γ)
    (hW : ∀ v, ((cylCreateList q γ X * cylAnnihilList q γ Y) (coreOfSector q γ N v) :
      CylFockSpace q γ) = W v)
    (K : ℝ) (hK : 0 ≤ K)
    (hb : ∀ lam : SectorPart q N, ‖W (cylSectorBasis q γ N lam)‖ ^ 2 ≤
      K * (1 + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * (X.length + Y.length))))
    (v : CylSectorSpace q γ N) (S : Finset (SectorPart q N)) :
    ‖∑ lam ∈ S, (cylSectorBasis q γ N).repr v lam • W (cylSectorBasis q γ N lam)‖ ^ 2 ≤
      K * (‖v‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset,
        ‖(cylSectorNumOp q γ N z ^ (X.length + Y.length)) v‖ ^ 2) := by
  rw [norm_sq_sum_of_orthogonal S _ fun l₁ l₂ hne ↦ by
    rw [inner_smul_left, inner_smul_right, coe_cylSectorBasis, ← hW, ← hW,
      coreOfSector_cylSectorOrbital, coreOfSector_cylSectorOrbital,
      cylWord_orbital_ortho q γ X Y N hne, mul_zero, mul_zero]]
  let m := X.length + Y.length
  let c : SectorPart q N → ℝ := fun lam ↦ ‖(cylSectorBasis q γ N).repr v lam‖ ^ 2
  have hterm : ∀ lam ∈ S,
      ‖(cylSectorBasis q γ N).repr v lam • W (cylSectorBasis q γ N lam)‖ ^ 2 ≤
        K * (c lam + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * m) * c lam) :=
    fun lam _ ↦ by
      rw [norm_smul, mul_pow]
      calc c lam * ‖W (cylSectorBasis q γ N lam)‖ ^ 2
          ≤ c lam * (K * (1 + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * m))) :=
            mul_le_mul_of_nonneg_left (hb lam) (sq_nonneg _)
        _ = K * (c lam + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * m) * c lam) := by
            rw [mul_add, mul_one, Finset.mul_sum, mul_add, Finset.mul_sum]
            conv_rhs => rw [mul_add, Finset.mul_sum]
            rw [mul_comm (c lam) K]
            exact congrArg (K * c lam + ·) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hz_le : ∀ z : ℕ, ∑ lam ∈ S, (lam.1.occ z : ℝ) ^ (2 * m) * c lam ≤
      ‖(cylSectorNumOp q γ N z ^ m) v‖ ^ 2 := fun z ↦ by
    have heq : ∑ lam ∈ S, (lam.1.occ z : ℝ) ^ (2 * m) * c lam =
        ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr ((cylSectorNumOp q γ N z ^ m) v) lam‖ ^ 2 :=
      Finset.sum_congr rfl fun lam _ ↦ by
        rw [repr_pow_cylSectorNumOp, norm_mul, norm_pow, Complex.norm_natCast, mul_pow,
          ← pow_mul, mul_comm m 2]
    rw [heq]; exact sum_repr_norm_sq_le q γ N _ S
  calc ∑ lam ∈ S, ‖(cylSectorBasis q γ N).repr v lam • W (cylSectorBasis q γ N lam)‖ ^ 2
      ≤ K * (∑ lam ∈ S, c lam +
          ∑ z ∈ (X ++ Y).toFinset, ∑ lam ∈ S, (lam.1.occ z : ℝ) ^ (2 * m) * c lam) := by
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_comm]
    _ ≤ K * (‖v‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset, ‖(cylSectorNumOp q γ N z ^ m) v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (sum_repr_norm_sq_le q γ N v S) (Finset.sum_le_sum fun z _ ↦ hz_le z)) hK

/-- Quantitative word-norm bound for `(c_X^* c_Y) v` valid for all statistics `q`. -/
theorem norm_sq_cylCreateList_annihilList_coreOfSector_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)]
    (X Y : List ℕ) (N : ℕ) (v : CylSectorSpace q γ N) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y) (coreOfSector q γ N v) :
        CylFockSpace q γ)‖ ^ 2 ≤
      ((X.length + 1 : ℝ) ^ X.length * 2 ^ (X.length + Y.length)) *
        (‖v‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset,
          ‖(cylSectorNumOp q γ N z ^ (X.length + Y.length)) v‖ ^ 2) := by
  obtain ⟨W, hW, _⟩ := exists_clm_cylWord q γ X Y N
  have hsum : HasSum (fun lam : SectorPart q N ↦
      (cylSectorBasis q γ N).repr v lam • W (cylSectorBasis q γ N lam)) (W v) := by
    simpa only [map_smul] using W.hasSum ((cylSectorBasis q γ N).hasSum_repr v)
  have htend := ((continuous_norm.pow 2).tendsto (W v)).comp hsum
  have hb : ∀ lam : SectorPart q N, ‖W (cylSectorBasis q γ N lam)‖ ^ 2 ≤
      ((X.length + 1 : ℝ) ^ X.length * 2 ^ (X.length + Y.length)) *
        (1 + ∑ z ∈ (X ++ Y).toFinset, (lam.1.occ z : ℝ) ^ (2 * (X.length + Y.length))) :=
    fun lam ↦ by
      have h := cylWord_orbital_norm_sq_le q γ X Y N lam
      rwa [← coreOfSector_cylSectorOrbital, hW, ← coe_cylSectorBasis] at h
  rw [hW]
  exact le_of_tendsto htend <| Filter.Eventually.of_forall
    (cylWord_finset_sum_le q γ X Y N W hW _ (by positivity) hb v)

/-- Nonempty-word form of `norm_sq_cylCreateList_annihilList_coreOfSector_le`. -/
theorem norm_sq_cylCreateList_annihilList_coreOfSector_le_of_nonempty (q : ℕ) (γ : ℝ)
    [Fact (0 < γ)] {X Y : List ℕ} (hXY : X ≠ [] ∨ Y ≠ []) (N : ℕ) (v : CylSectorSpace q γ N) :
    ‖((cylCreateList q γ X * cylAnnihilList q γ Y) (coreOfSector q γ N v) :
        CylFockSpace q γ)‖ ^ 2 ≤
      ((X.length + 1 : ℝ) ^ X.length * 2 ^ (X.length + Y.length)) *
        ((X.length + Y.length : ℝ) * ‖v‖ ^ 2 + ∑ z ∈ (X ++ Y).toFinset,
          ‖(cylSectorNumOp q γ N z ^ (X.length + Y.length)) v‖ ^ 2) := by
  have h1 : (1 : ℝ) ≤ X.length + Y.length := by
    rcases hXY with hX | hY
    · have := List.length_pos_of_ne_nil hX; exact_mod_cast (by omega : 1 ≤ X.length + Y.length)
    · have := List.length_pos_of_ne_nil hY; exact_mod_cast (by omega : 1 ≤ X.length + Y.length)
  refine (norm_sq_cylCreateList_annihilList_coreOfSector_le q γ X Y N v).trans ?_
  gcongr; exact le_mul_of_one_le_left (sq_nonneg _) h1

/-- Norm-square bound for `O.toEnd q γ` on a sector vector `v ∈ CylSectorSpace q γ N`. -/
theorem LocalObs.norm_sq_toEnd_coreOfSector_le (q : ℕ) (γ : ℝ) [Fact (0 < γ)] (O : LocalObs)
    (N : ℕ) (v : CylSectorSpace q γ N) :
    ‖(O.toEnd q γ (coreOfSector q γ N v) : CylFockSpace q γ)‖ ^ 2 ≤
      ((O.createList.length + 1 : ℝ) ^ O.createList.length *
          2 ^ (O.createList.length + O.annihilList.length)) *
        ((O.createList.length + O.annihilList.length : ℝ) * ‖v‖ ^ 2 +
          ∑ z ∈ O.supp,
            ‖(cylSectorNumOp q γ N z ^ (O.createList.length + O.annihilList.length)) v‖ ^ 2) := by
  rw [LocalObs.toEnd_def, LocalObs.supp_def, ← List.toFinset_append]
  exact norm_sq_cylCreateList_annihilList_coreOfSector_le_of_nonempty q γ
    (Or.inl O.createList_ne_nil) N v

end WordsNumOpAndBounds

end Papers.arxiv_2601_12165

end
