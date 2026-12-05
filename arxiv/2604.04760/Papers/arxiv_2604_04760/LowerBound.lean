module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedikt Pago, "Optimal Lower Bounds for
   Symmetric Modular Circuits", arXiv:2604.04760, https://arxiv.org/abs/2604.04760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2604_04760.PeriodicityEngine

import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Symmetric and Nested-Symmetric Circuit Lower Bounds (Sections 3 & 4)

This module instantiates `PeriodicityEngine` for both symmetry groups of `arXiv:2604.04760`:

1. **Section 3 (`Sym_n`-symmetric circuits)**:
   - `inductionPeriodLength` (`lem:inductionPeriodLength`), `upperboundPeriodLength`
     (`cor:upperboundPeriodLength`), `mainSupportLowerBound` (`thm:mainSupportLowerBound`, for
     `n ≥ 3`), and `cor_sizeLowerBound` (`cor:sizeLowerBound`, for `n > 8, m > 3`).
2. **Section 4 (`Aut(T_n^k)`-symmetric circuits)**:
   - `inductionPeriodLengthNested` (`lem:inductionPeriodLengthNested`),
     `upperboundPeriodLengthNested` (`cor:upperboundPeriodLengthNested`),
     `mainSupportLowerBoundNested` (`thm:mainSupportLowerBoundNested`, for `|B| ≥ 3`), and
     `cor_sizeLowerBoundNested` (`cor:sizeLowerBoundNested`, for `k_min > 8, m > 3`).
3. **Public Case-1 counterexamples**:
   - `claim_sizeOfGroupedSets_fixedRep_counterexample`: refutes the literal fixed-representative
     grouping formula in `claim:sizeOfGroupedSets` (`arxiv_version.tex:688-727`) on `n = 4`.
   - `thm_mainSupportLowerBound_n1_counterexample`: refutes the `n = 1` boundary case of
     `thm:mainSupportLowerBound` (`arxiv_version.tex:545`).
-/

public section

namespace Papers.arxiv_2604_04760

/-! ### Part 1: Section 3 — Fully Symmetric Circuit Lower Bounds (`Sym_n`) -/

section SymLowerBound

/-- Helper: `gateSupport` of the root gate of a rigid `Sym_n`-symmetric circuit (`n ≥ 1`) is `∅`. -/
theorem gateSupport_root_sym {m n : ℕ} (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid) (hn : 1 ≤ n) :
    gateSupport C hsym hrig C.root = ∅ := by
  have hsup0 : IsSupport (C.gateStab ⊤ hsym hrig C.root) ∅ := by
    rw [isSupport_iff]
    intro π _
    rw [C.mem_gateStab_iff]
    refine ⟨trivial, ?_⟩
    rw [C.actGate_eq]
    exact (ModCircuit.isAut_of_mem_autGroup (C.liftAut ⊤ hsym hrig ⟨π, trivial⟩).2).map_root
  have hsub : gateSupport C hsym hrig C.root ⊆ ∅ := by
    rw [gateSupport_eq]
    exact minSupport_subset_of_isSupport hsup0 (by simp; omega)
  exact Finset.subset_empty.mp hsub

/-- `lem:inductionPeriodLength` (Section 3): in any rigid `Sym_n`-symmetric `MOD_m`-circuit
(`m > 0, n ≥ 3`) where every gate has a small support of size `≤ s`, every gate `g` computes a
`Stab•(supp(g))`-periodic function with period `q(m, s) = periodBound m s`. -/
theorem inductionPeriodLength {m n s : ℕ} (hm : 0 < m) (hn : 3 ≤ n) (C : ModCircuit m n)
    (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g))
    (hs : maxSup C hsym hrig ≤ s) (g : C.Gate) :
    IsPartialSymPeriodic (gateSupport C hsym hrig g) (fun x ↦ C.evalGate x g) (periodBound m s)
      := by
  rw [isPartialSymPeriodic_iff]
  refine ⟨periodBound_pos hm s, ?_⟩
  let res : (⊤ : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin n)))) →* Equiv.Perm (Fin n) :=
    { toFun := fun σ ↦ σ.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hcard : ∀ u : C.Gate, (gateSupport C hsym hrig u).card ≤ s := fun u ↦
    le_trans (card_gateSupport_le_maxSup C hsym hrig u) hs
  have hsup : ∀ (u : C.Gate) (π : Equiv.Perm (Fin n)),
      π ∈ pointwiseStab (gateSupport C hsym hrig u) →
      ∃ σ : (⊤ : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin n)))),
        res σ = π ∧ C.actGate ⊤ hsym hrig σ.1 u = u := by
    intro u π hπ
    have hmin : IsSupport (C.gateStab ⊤ hsym hrig u) (gateSupport C hsym hrig u) := by
      rw [gateSupport_eq]
      exact (isUniqueMinSupport_iff.mp (minSupport_isUniqueMinSupport (hsmall u))).1
    have hmem := (isSupport_iff.mp hmin) hπ
    rcases (C.mem_gateStab_iff ⊤ hsym hrig u π).mp hmem with ⟨_, hact⟩
    exact ⟨⟨⟨π, trivial⟩, trivial⟩, rfl, hact⟩
  have hmove : ∀ (u : C.Gate) (σ : (⊤ : Subgroup (⊤ : Subgroup (Equiv.Perm (Fin n))))),
      gateSupport C hsym hrig (C.actGate ⊤ hsym hrig σ.1 u) =
        (gateSupport C hsym hrig u).image (res σ) := fun u σ ↦
    supportsMoveWithPermutation_sym C hsym hrig (hsmall u) σ.1.1
  have hbase : ∀ (i : Fin n) (w₁ w₂ : Fin n → Bool),
      (∀ b ∈ gateSupport C hsym hrig (Sum.inl i), w₁ b = w₂ b) → w₁ i = w₂ i := by
    intro i w₁ w₂ hag
    exact hag i (by rw [gateSupport_inl C hsym hrig hn i]; exact Finset.mem_singleton_self i)
  intro x y hag hwt
  exact abstract_periodicity_induction (C := C) (Γ := ⊤) (hsym := hsym) (hrig := hrig)
    hm s res id (fun _ _ _ ↦ rfl) (gateSupport C hsym hrig) hcard hsup hmove hbase g x y hag hwt

/-- `cor:upperboundPeriodLength`: in the setting of `lem:inductionPeriodLength`, the function
`C.eval` computed at the output gate of `C` is `Sym_n`-periodic with period
`periodBound m s ≤ m * s ^ r` (where `r = m.primeFactors.card` and `1 ≤ s`). -/
theorem upperboundPeriodLength {m n s : ℕ} (hm : 0 < m) (hn : 3 ≤ n) (hs1 : 1 ≤ s)
    (C : ModCircuit m n) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g))
    (hs : maxSup C hsym hrig ≤ s) :
    IsSymPeriodic C.eval (periodBound m s) ∧ periodBound m s ≤ m * s ^ m.primeFactors.card := by
  have hroot := inductionPeriodLength hm hn C hsym hrig hsmall hs C.root
  rw [gateSupport_root_sym C hsym hrig (by omega)] at hroot
  rw [isPartialSymPeriodic_iff] at hroot
  refine ⟨isSymPeriodic_iff.mpr ⟨hroot.1, fun x y hwt ↦ ?_⟩, periodBound_le_mul_pow hs1⟩
  rw [C.eval_eq, C.eval_eq]
  exact hroot.2 x y (fun _ h ↦ absurd h (Finset.notMem_empty _)) hwt

/-- `thm:mainSupportLowerBound` (natural-number form, for `n ≥ 3`): if `m > 3`, `r` is the number
of distinct prime divisors of `m`, and `m * (maxSup C)^r ≤ n`, then `C` cannot compute `AND_n`. -/
theorem mainSupportLowerBound_nat {m n : ℕ} (hm : 3 < m) (hn : 3 ≤ n)
    (C : ModCircuit m n) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g))
    (hsup_lt : m * (maxSup C hsym hrig) ^ m.primeFactors.card ≤ n) :
    ¬ C.Computes (andFun n) := by
  have hs1 : 1 ≤ maxSup C hsym hrig := one_le_maxSup C hsym hrig hn
  rcases upperboundPeriodLength (by omega) hn hs1 C hsym hrig hsmall le_rfl with ⟨hper, hle⟩
  intro hcomp
  have heq : C.eval = andFun n := funext (C.computes_iff.mp hcomp)
  rw [heq] at hper
  exact andFun_not_periodic (le_trans hle hsup_lt) hper

/-- `thm:mainSupportLowerBound` (exact real-exponent form from `arxiv_version.tex:542`, for
`n ≥ 3`): if `m > 3`, `r = m.primeFactors.card`, and `maxSup(C) < (n / m)^(1/r)`, then `C` does
not compute `AND_n`. -/
theorem mainSupportLowerBound {m n : ℕ} (hm : 3 < m) (hn : 3 ≤ n)
    (C : ModCircuit m n) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g))
    (hsup_lt : (maxSup C hsym hrig : ℝ) <
      ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ))) :
    ¬ C.Computes (andFun n) := by
  have hr_pos : 0 < m.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos_r : (0 : ℝ) < (m.primeFactors.card : ℝ) := by positivity
  have hpow : ((maxSup C hsym hrig : ℝ) ^ m.primeFactors.card) < (n : ℝ) / (m : ℝ) := by
    have h1 := Real.rpow_lt_rpow (Nat.cast_nonneg _) hsup_lt hr_pos_r
    rw [Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos_r.ne',
      Real.rpow_one] at h1
    exact h1
  have hmul : (m : ℝ) * (maxSup C hsym hrig : ℝ) ^ m.primeFactors.card < (n : ℝ) := by
    rwa [lt_div_iff₀' hm_pos] at hpow
  have hnat : m * (maxSup C hsym hrig) ^ m.primeFactors.card < n := by
    exact_mod_cast hmul
  exact mainSupportLowerBound_nat hm hn C hsym hrig hsmall (le_of_lt hnat)

/-- `cor:sizeLowerBound` (`arxiv_version.tex:550`): for `m > 3` and `n > 8`, every rigid
`Sym_n`-symmetric `MOD_m`-circuit computing `AND_n` has at least `C(n, ⌈(n/m)^(1/r)⌉)` gates. -/
theorem cor_sizeLowerBound {m n : ℕ} (hm : 3 < m) (hn : 8 < n)
    (C : ModCircuit m n) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid)
    (hcomp : C.Computes (andFun n)) :
    Nat.choose n (Nat.ceil (((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)))) ≤
      C.vertexCount := by
  set r := m.primeFactors.card
  set x : ℝ := ((n : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
  set k : ℕ := Nat.ceil x
  have hr_pos : 0 < r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hx_pos : 0 < x := by positivity
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hk4 : 4 * k ≤ n + 3 := by
    have hle_nm : x ≤ max 1 ((n : ℝ) / (m : ℝ)) := by
      by_cases h1 : 1 ≤ (n : ℝ) / (m : ℝ)
      · have hle1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hr_pos
        have hrp := Real.rpow_le_rpow_of_exponent_le h1 hle1
        rw [Real.rpow_one] at hrp
        exact le_trans hrp (le_max_right _ _)
      · push Not at h1
        have hrp : x ≤ 1 := Real.rpow_le_one (by positivity) (le_of_lt h1) (by positivity)
        exact le_trans hrp (le_max_left _ _)
    have hle_n4 : max 1 ((n : ℝ) / (m : ℝ)) ≤ ((n + 3) / 4 : ℕ) := by
      have hq : (n : ℝ) / 4 ≤ ((n + 3) / 4 : ℕ) := by
        have hnat : n ≤ 4 * ((n + 3) / 4) := by omega
        have hreal : (n : ℝ) ≤ 4 * (((n + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      apply max_le
      · have : 1 ≤ (n + 3) / 4 := by omega
        exact_mod_cast this
      · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm4) hq
    have hk_le : k ≤ (n + 3) / 4 := Nat.ceil_le.mpr (le_trans hle_nm hle_n4)
    omega
  by_contra hlt
  push Not at hlt
  have hmax_lt : C.maxOrb ⊤ hsym hrig < Nat.choose n k :=
    lt_of_le_of_lt (C.maxOrb_le_vertexCount ⊤ hsym hrig) hlt
  rcases supportSizes_sym C hsym hrig hn hk1 hk4 hmax_lt with ⟨hsmall, hmaxSup_lt⟩
  have hsup_lt_x : (maxSup C hsym hrig : ℝ) < x := by
    by_cases hk_eq : k = 1
    · have h1 := one_le_maxSup C hsym hrig (by omega)
      omega
    · have hle_pred : maxSup C hsym hrig ≤ k - 1 := by omega
      have hpred_lt : ((k - 1 : ℕ) : ℝ) < x := (Nat.lt_ceil).mp (by omega)
      exact lt_of_le_of_lt (by exact_mod_cast hle_pred) hpred_lt
  exact mainSupportLowerBound hm (by omega) C hsym hrig (fun g ↦ (hsmall g).1) hsup_lt_x hcomp

end SymLowerBound

/-! ### Part 2: Section 4 — Nested Block-Symmetric Circuit Lower Bounds (`Aut(T_n^k)`) -/

section NestedLowerBound

variable {h : ℕ} {k : Fin h → ℕ}

/-- The `B`-support of the root gate of a rigid `Aut(T_n^k)`-symmetric circuit (`|B| ≥ 1`)
is `∅`. -/
theorem gateBlockSupport_root_nested {m : ℕ} (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hB1 : 1 ≤ k B.level) :
    gateBlockSupport C hsym hrig B C.root = ∅ := by
  have hsup0 : IsSupport (gateBlockStab C hsym hrig B C.root) ∅ := by
    rw [isSupport_iff]
    intro π _
    rw [gateBlockStab_eq, mem_blockRestriction_iff]
    refine ⟨treeBlockLift B π, ?_, treeBlockRestrict_treeBlockLift B π⟩
    rw [mem_gateTreeStab_iff, C.actGate_eq]
    exact (ModCircuit.isAut_of_mem_autGroup
      (C.liftAut (treeAutSubgroup k) hsym hrig _).2).map_root
  have hsub : gateBlockSupport C hsym hrig B C.root ⊆ ∅ := by
    rw [gateBlockSupport_eq]
    exact minSupport_subset_of_isSupport hsup0 (by simp; omega)
  exact Finset.subset_empty.mp hsub

/-- `lem:inductionPeriodLengthNested` (Section 4): in any rigid `Aut(T_n^k)`-symmetric
`MOD_m`-circuit (`m > 0`, `∀ j, 0 < k j`, `|B| ≥ 3`) where every gate has a small `B`-support of
size `≤ s`, every gate `g` is partially `B`-periodic with period `q(m, s) = periodBound m s`. -/
theorem inductionPeriodLengthNested {m s : ℕ} (hm : 0 < m) (hkpos : ∀ j : Fin h, 0 < k j)
    (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hB3 : 3 ≤ k B.level)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (gateBlockStab C hsym hrig B g))
    (hs : maxSupBlock C hsym hrig B ≤ s) (g : C.Gate) :
    IsPartialBlockPeriodic B (gateBlockSupport C hsym hrig B g) (fun x ↦ C.evalGate x g)
      (periodBound m s) := by
  classical
  rw [isPartialBlockPeriodic_iff]
  refine ⟨periodBound_pos hm s, ?_⟩
  intro β₁ β₂ hconst₁ hconst₂ hag_out hag_S hwt
  have hdisj : ∀ c₁ c₂ : Fin (k B.level), c₁ ≠ c₂ →
      Disjoint (subtreeLeaves (B.node c₁)) (subtreeLeaves (B.node c₂)) :=
    fun _ _ hne ↦ subtreeLeaves_disjoint B hne
  -- Express `β₁` and `β₂` as `liftBlockAssign B c₀ w₁` and `liftBlockAssign B c₀ w₂`.
  let c₀ : Bool := if hex : ∃ i : Fin (treeLeafCount k), i ∉ blockLeaves B then
    β₁ hex.choose else true
  let w₁ : Fin (k B.level) → Bool := fun c ↦ β₁ (subtreeLeaves_nonempty hkpos (B.node c)).choose
  let w₂ : Fin (k B.level) → Bool := fun c ↦ β₂ (subtreeLeaves_nonempty hkpos (B.node c)).choose
  have hβ₁_eq : β₁ = liftBlockAssign B c₀ w₁ := by
    funext i
    by_cases hi : i ∈ blockLeaves B
    · rcases mem_blockLeaves_iff.mp hi with ⟨c, hc⟩
      rw [liftBlockAssign_eq_of_mem B c₀ w₁ hc hdisj]
      exact (isBlockConstant_iff.mp hconst₁).1 c i _ hc
        (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
    · rw [liftBlockAssign_eq_of_not_mem B c₀ w₁ hi]
      have hex : ∃ i' : Fin (treeLeafCount k), i' ∉ blockLeaves B := ⟨i, hi⟩
      dsimp only [c₀]
      simp only [hex, ↓reduceDIte]
      exact (isBlockConstant_iff.mp hconst₁).2 i hex.choose hi hex.choose_spec
  have hβ₂_eq : β₂ = liftBlockAssign B c₀ w₂ := by
    funext i
    by_cases hi : i ∈ blockLeaves B
    · rcases mem_blockLeaves_iff.mp hi with ⟨c, hc⟩
      rw [liftBlockAssign_eq_of_mem B c₀ w₂ hc hdisj]
      exact (isBlockConstant_iff.mp hconst₂).1 c i _ hc
        (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
    · rw [liftBlockAssign_eq_of_not_mem B c₀ w₂ hi]
      have hex : ∃ i' : Fin (treeLeafCount k), i' ∉ blockLeaves B := ⟨i, hi⟩
      dsimp only [c₀]
      simp only [hex, ↓reduceDIte]
      rw [hag_out hex.choose hex.choose_spec]
      exact (isBlockConstant_iff.mp hconst₂).2 i hex.choose hi hex.choose_spec
  have hw₁_wt : hammingWeight w₁ = blockWeight B β₁ := by
    rw [blockWeight_eq_card, hammingWeight_eq_card_filter]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw i hi
      have heq := (isBlockConstant_iff.mp hconst₁).1 c i _ hi
        (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
      exact heq.trans hw
    · intro hall
      exact hall _ (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
  have hw₂_wt : hammingWeight w₂ = blockWeight B β₂ := by
    rw [blockWeight_eq_card, hammingWeight_eq_card_filter]
    congr 1; ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hw i hi
      have heq := (isBlockConstant_iff.mp hconst₂).1 c i _ hi
        (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
      exact heq.trans hw
    · intro hall
      exact hall _ (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
  have hag_w : ∀ c ∈ gateBlockSupport C hsym hrig B g, w₁ c = w₂ c := fun c hc ↦
    hag_S c hc _ (subtreeLeaves_nonempty hkpos (B.node c)).choose_spec
  have hwt_w : hammingWeight w₂ = hammingWeight w₁ + periodBound m s := by
    rw [hw₁_wt, hw₂_wt]; exact hwt
  rw [hβ₁_eq, hβ₂_eq]
  -- Define `G ≤ treeAutSubgroup k` as the image of `treeBlockStab B` under `treeAutSubgroupHom k`.
  let G : Subgroup (treeAutSubgroup k) := (treeBlockStab B).map (treeAutSubgroupHom k)
  have hinj_hom : Function.Injective (treeAutSubgroupHom k) := by
    intro σ₁ σ₂ h12
    have hval : treeAutToPerm k σ₁ = treeAutToPerm k σ₂ := by
      rw [← treeAutSubgroupHom_val k σ₁, ← treeAutSubgroupHom_val k σ₂]
      exact congrArg Subtype.val h12
    exact treeAutToPerm_injective hkpos hval
  have hmem_G : ∀ σ : G, ∃ τ : treeBlockStab B, treeAutSubgroupHom k τ.1 = σ.1 := fun σ ↦ by
    rcases σ.2 with ⟨τ, hτB, hτ⟩
    exact ⟨⟨τ, hτB⟩, hτ⟩
  let toStab : G → treeBlockStab B := fun σ ↦ (hmem_G σ).choose
  have htoStab : ∀ σ : G, treeAutSubgroupHom k (toStab σ).1 = σ.1 :=
    fun σ ↦ (hmem_G σ).choose_spec
  have htoStab_one : toStab 1 = 1 := by
    apply Subtype.ext
    apply hinj_hom
    rw [htoStab 1, Subgroup.coe_one, Subgroup.coe_one, map_one]
  have htoStab_mul : ∀ σ₁ σ₂ : G, toStab (σ₁ * σ₂) = toStab σ₁ * toStab σ₂ := fun σ₁ σ₂ ↦ by
    apply Subtype.ext
    apply hinj_hom
    rw [htoStab (σ₁ * σ₂), Subgroup.coe_mul, Subgroup.coe_mul, map_mul, htoStab σ₁, htoStab σ₂]
  let res : G →* Equiv.Perm (Fin (k B.level)) :=
    { toFun := fun σ ↦ treeBlockRestrict B (toStab σ)
      map_one' := by rw [htoStab_one, map_one]
      map_mul' := fun σ₁ σ₂ ↦ by rw [htoStab_mul, map_mul] }
  have hequiv : ∀ (σ : G) (w : Fin (k B.level) → Bool) (i : Fin (treeLeafCount k)),
      liftBlockAssign B c₀ w (σ.1.1⁻¹ i) = liftBlockAssign B c₀ (fun b ↦ w ((res σ)⁻¹ b)) i := by
    intro σ w i
    have h1 := liftBlockAssign_comp_treeBlockStab B (toStab σ) c₀ w i
    have hσeq : treeAutToPerm k (toStab σ).1 = σ.1.1 := by
      rw [← treeAutSubgroupHom_val k (toStab σ).1, htoStab σ]
    rwa [hσeq] at h1
  have hcard : ∀ u : C.Gate, (gateBlockSupport C hsym hrig B u).card ≤ s := fun u ↦
    le_trans (card_gateBlockSupport_le_maxSupBlock C hsym hrig B u) hs
  have hsup : ∀ (u : C.Gate) (π : Equiv.Perm (Fin (k B.level))),
      π ∈ pointwiseStab (gateBlockSupport C hsym hrig B u) →
      ∃ σ : G, res σ = π ∧ C.actGate (treeAutSubgroup k) hsym hrig σ.1 u = u := by
    intro u π hπ
    have hmin : IsSupport (gateBlockStab C hsym hrig B u) (gateBlockSupport C hsym hrig B u) := by
      rw [gateBlockSupport_eq]
      exact (isUniqueMinSupport_iff.mp (minSupport_isUniqueMinSupport (hsmall u))).1
    have hmem := (isSupport_iff.mp hmin) hπ
    rw [gateBlockStab_eq, mem_blockRestriction_iff] at hmem
    rcases hmem with ⟨τ, hτstab, hτres⟩
    let σ : G := ⟨treeAutSubgroupHom k τ.1, ⟨τ.1, τ.2, rfl⟩⟩
    have hto : toStab σ = τ := Subtype.ext (hinj_hom (htoStab σ))
    refine ⟨σ, by change treeBlockRestrict B (toStab σ) = π; rw [hto, hτres], ?_⟩
    exact (mem_gateTreeStab_iff C hsym hrig u τ.1).mp hτstab
  have hmove : ∀ (u : C.Gate) (σ : G),
      gateBlockSupport C hsym hrig B (C.actGate (treeAutSubgroup k) hsym hrig σ.1 u) =
        (gateBlockSupport C hsym hrig B u).image (res σ) := by
    intro u σ
    rw [← htoStab σ]
    exact supportsMoveWithPermutation_nested C hsym hrig B (hsmall u) (toStab σ)
  have hbase : ∀ (i : Fin (treeLeafCount k)) (w₁' w₂' : Fin (k B.level) → Bool),
      (∀ b ∈ gateBlockSupport C hsym hrig B (Sum.inl i), w₁' b = w₂' b) →
      liftBlockAssign B c₀ w₁' i = liftBlockAssign B c₀ w₂' i := by
    intro i w₁' w₂' hag'
    by_cases hi : i ∈ blockLeaves B
    · rcases mem_blockLeaves_iff.mp hi with ⟨c, hc⟩
      rw [liftBlockAssign_eq_of_mem B c₀ w₁' hc hdisj,
        liftBlockAssign_eq_of_mem B c₀ w₂' hc hdisj]
      exact hag' c (by
        rw [gateBlockSupport_inl C hsym hrig B hB3 hc]; exact Finset.mem_singleton_self c)
    · rw [liftBlockAssign_eq_of_not_mem B c₀ w₁' hi, liftBlockAssign_eq_of_not_mem B c₀ w₂' hi]
  exact abstract_periodicity_induction (C := C) (Γ := treeAutSubgroup k)
    (hsym := hsym) (hrig := hrig) hm s res (liftBlockAssign B c₀) hequiv
    (gateBlockSupport C hsym hrig B) hcard hsup hmove hbase g w₁ w₂ hag_w hwt_w

/-- `cor:upperboundPeriodLengthNested`: in the setting of `lem:inductionPeriodLengthNested`, the
output function `C.eval` is `B`-periodic with period `periodBound m s ≤ m * s ^ r`. -/
theorem upperboundPeriodLengthNested {m s : ℕ} (hm : 0 < m) (hkpos : ∀ j : Fin h, 0 < k j)
    (hs1 : 1 ≤ s) (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hB3 : 3 ≤ k B.level)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (gateBlockStab C hsym hrig B g))
    (hs : maxSupBlock C hsym hrig B ≤ s) :
    IsBlockPeriodic B C.eval (periodBound m s) ∧ periodBound m s ≤ m * s ^ m.primeFactors.card := by
  have hroot := inductionPeriodLengthNested hm hkpos C hsym hrig B hB3 hsmall hs C.root
  rw [gateBlockSupport_root_nested C hsym hrig B (by omega)] at hroot
  rw [isPartialBlockPeriodic_iff] at hroot
  refine ⟨isBlockPeriodic_iff.mpr ⟨hroot.1, fun β₁ β₂ hc₁ hc₂ hout hwt ↦ ?_⟩,
    periodBound_le_mul_pow hs1⟩
  rw [C.eval_eq, C.eval_eq]
  exact hroot.2 β₁ β₂ hc₁ hc₂ hout (fun _ h ↦ absurd h (Finset.notMem_empty _)) hwt

/-- `thm:mainSupportLowerBoundNested` (natural-number form, for `|B| ≥ 3`): if `m > 3` and
`m * (maxSup_B C)^r ≤ |B|`, then `C` does not compute `AND_n`. -/
theorem mainSupportLowerBoundNested_nat {m : ℕ} (hm : 3 < m) (hkpos : ∀ j : Fin h, 0 < k j)
    (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hB3 : 3 ≤ k B.level)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (gateBlockStab C hsym hrig B g))
    (hsup_lt : m * (maxSupBlock C hsym hrig B) ^ m.primeFactors.card ≤ k B.level) :
    ¬ C.Computes (andFun (treeLeafCount k)) := by
  have hs1 : 1 ≤ maxSupBlock C hsym hrig B := one_le_maxSupBlock C hsym hrig hkpos B hB3
  rcases upperboundPeriodLengthNested (by omega) hkpos hs1 C hsym hrig B hB3 hsmall le_rfl with
    ⟨hper, hle⟩
  intro hcomp
  have heq : C.eval = andFun (treeLeafCount k) := funext (C.computes_iff.mp hcomp)
  rw [heq] at hper
  exact nestedBlockPeriod_not_andFun hkpos B (le_trans hle hsup_lt) hper rfl

/-- `thm:mainSupportLowerBoundNested` (exact real-exponent form from `arxiv_version.tex:811`, for
`|B| ≥ 3`): if `m > 3`, `r = m.primeFactors.card`, and `maxSup_B(C) < (|B| / m)^(1/r)`, then `C`
does not compute `AND_n`. -/
theorem mainSupportLowerBoundNested {m : ℕ} (hm : 3 < m) (hkpos : ∀ j : Fin h, 0 < k j)
    (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (B : TreeBlock k) (hB3 : 3 ≤ k B.level)
    (hsmall : ∀ g : C.Gate, HasSmallSupport (gateBlockStab C hsym hrig B g))
    (hsup_lt : (maxSupBlock C hsym hrig B : ℝ) <
      ((k B.level : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ))) :
    ¬ C.Computes (andFun (treeLeafCount k)) := by
  have hr_pos : 0 < m.primeFactors.card :=
    Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hr_pos_r : (0 : ℝ) < (m.primeFactors.card : ℝ) := by positivity
  have hpow : ((maxSupBlock C hsym hrig B : ℝ) ^ m.primeFactors.card) <
      (k B.level : ℝ) / (m : ℝ) := by
    have h1 := Real.rpow_lt_rpow (Nat.cast_nonneg _) hsup_lt hr_pos_r
    rw [Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div_mul_cancel hr_pos_r.ne',
      Real.rpow_one] at h1
    exact h1
  have hmul : (m : ℝ) * (maxSupBlock C hsym hrig B : ℝ) ^ m.primeFactors.card <
      (k B.level : ℝ) := by
    rwa [lt_div_iff₀' hm_pos] at hpow
  have hnat : m * (maxSupBlock C hsym hrig B) ^ m.primeFactors.card < k B.level := by
    exact_mod_cast hmul
  exact mainSupportLowerBoundNested_nat hm hkpos C hsym hrig B hB3 hsmall (le_of_lt hnat)

/-- Block-level form of `cor:sizeLowerBoundNested`: for any block `B` with `|B| > 8` (and all
`k j > 0`), any rigid `Aut(T_n^k)`-symmetric `MOD_m`-circuit (`m > 3`) computing `AND_n` has at
least `C(|B|, ⌈(|B|/m)^(1/r)⌉)` gates. -/
theorem cor_sizeLowerBoundNested_of_block {m : ℕ} (hm : 3 < m) (hkpos : ∀ j : Fin h, 0 < k j)
    (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (hcomp : C.Computes (andFun (treeLeafCount k)))
    (B : TreeBlock k) (hB8 : 8 < k B.level) :
    Nat.choose (k B.level)
      (Nat.ceil (((k B.level : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)))) ≤
      C.vertexCount := by
  set r := m.primeFactors.card
  set x : ℝ := ((k B.level : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (r : ℝ))
  set kB : ℕ := Nat.ceil x
  have hr_pos : 0 < r := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
  have hx_pos : 0 < x := by positivity
  have hk1 : 1 ≤ kB := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx_pos).ne'
  have hk4 : 4 * kB ≤ k B.level + 3 := by
    have hle_nm : x ≤ max 1 ((k B.level : ℝ) / (m : ℝ)) := by
      by_cases h1 : 1 ≤ (k B.level : ℝ) / (m : ℝ)
      · have hle1 : (1 : ℝ) / (r : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hr_pos
        have hrp := Real.rpow_le_rpow_of_exponent_le h1 hle1
        rw [Real.rpow_one] at hrp
        exact le_trans hrp (le_max_right _ _)
      · push Not at h1
        have hrp : x ≤ 1 := Real.rpow_le_one (by positivity) (le_of_lt h1) (by positivity)
        exact le_trans hrp (le_max_left _ _)
    have hle_n4 : max 1 ((k B.level : ℝ) / (m : ℝ)) ≤ ((k B.level + 3) / 4 : ℕ) := by
      have hq : (k B.level : ℝ) / 4 ≤ ((k B.level + 3) / 4 : ℕ) := by
        have hnat : k B.level ≤ 4 * ((k B.level + 3) / 4) := by omega
        have hreal : (k B.level : ℝ) ≤ 4 * (((k B.level + 3) / 4 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      apply max_le
      · have : 1 ≤ (k B.level + 3) / 4 := by omega
        exact_mod_cast this
      · have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
        exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hm4) hq
    have hk_le : kB ≤ (k B.level + 3) / 4 := Nat.ceil_le.mpr (le_trans hle_nm hle_n4)
    omega
  by_contra hlt
  push Not at hlt
  have hmax_lt : C.maxOrb (treeBlockStabSubgroup B)
      (isSymmetric_treeBlockStabSubgroup C hsym B) hrig < Nat.choose (k B.level) kB :=
    lt_of_le_of_lt (C.maxOrb_le_vertexCount _ _ hrig) hlt
  rcases supportSizes_nested C hsym hrig B hB8 hk1 hk4 hmax_lt with ⟨hsmall, hmaxSup_lt⟩
  have hsup_lt_x : (maxSupBlock C hsym hrig B : ℝ) < x := by
    by_cases hk_eq : kB = 1
    · have h1 := one_le_maxSupBlock C hsym hrig hkpos B (by omega)
      omega
    · have hle_pred : maxSupBlock C hsym hrig B ≤ kB - 1 := by omega
      have hpred_lt : ((kB - 1 : ℕ) : ℝ) < x := (Nat.lt_ceil).mp (by omega)
      exact lt_of_le_of_lt (by exact_mod_cast hle_pred) hpred_lt
  exact mainSupportLowerBoundNested hm hkpos C hsym hrig B (by omega)
    (fun g ↦ (hsmall g).1) hsup_lt_x hcomp

/-- `cor:sizeLowerBoundNested` (`arxiv_version.tex:819`): for `h ≥ 1`, `m > 3`, and
`∀ j, 8 < k j` (so `k_min > 8`), setting `k_max = Finset.univ.sup k`, every rigid
`Aut(T_n^k)`-symmetric `MOD_m`-circuit computing `AND_n` has at least
`C(k_max, ⌈(k_max/m)^(1/r)⌉)` gates. -/
theorem cor_sizeLowerBoundNested {m : ℕ} (hm : 3 < m) (hh : 0 < h)
    (hk8 : ∀ j : Fin h, 8 < k j)
    (C : ModCircuit m (treeLeafCount k))
    (hsym : C.IsSymmetric (treeAutSubgroup k)) (hrig : C.IsRigid)
    (hcomp : C.Computes (andFun (treeLeafCount k))) :
    let kmax := Finset.univ.sup k
    Nat.choose kmax (Nat.ceil (((kmax : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)))) ≤
      C.vertexCount := by
  intro kmax
  have hne : (Finset.univ : Finset (Fin h)).Nonempty := ⟨⟨0, hh⟩, Finset.mem_univ _⟩
  rcases Finset.exists_max_image Finset.univ k hne with ⟨jmax, _, hjmax⟩
  have hkmax_eq : kmax = k jmax := by
    apply le_antisymm
    · exact Finset.sup_le (fun j hj ↦ hjmax j hj)
    · exact Finset.le_sup (f := k) (Finset.mem_univ jmax)
  have hkpos : ∀ j : Fin h, 0 < k j := fun j ↦ by have := hk8 j; omega
  let B : TreeBlock k := ⟨jmax, fun r ↦ ⟨0, hkpos r.1⟩⟩
  rw [hkmax_eq]
  exact cor_sizeLowerBoundNested_of_block hm hkpos C hsym hrig hcomp B (hk8 jmax)

end NestedLowerBound

/-! ### Part 3: Public Case-1 Source Counterexamples -/

section SourceCounterexamples

/-- Public Case-1 counterexample to the literal fixed-representative grouping formula in
`claim:sizeOfGroupedSets` (`arxiv_version.tex:688-727`): on `n = 4` with `S_g = ∅`, orbit `O`
indexed by the 6 unordered pairs `{(i, j) : Fin 4 × Fin 4 | i < j}` (ordered naturally as in the
proof of `claim:sizeOfGroupedSets`), pattern `γ = (false, true)` (`|γ|_1 = 1, |γ|_0 = 1`), and
weight-2 assignment `β = (false, true, true, false)`, the literal grouped set `O_{β, γ}` has
cardinality `2`, which is not of the form `C(|β|_1, |γ|_1) * C(|β|_0, |γ|_0) * λ = 4 * λ` for any
`λ : ℕ` (and across weight-2 assignments `β`, `|O_{β, γ}|` takes values `0`, `2`, and `4`). -/
theorem claim_sizeOfGroupedSets_fixedRep_counterexample :
    let O : Finset (Fin 4 × Fin 4) := Finset.univ.filter (fun p ↦ p.1 < p.2)
    let β₁ : Fin 4 → Bool := fun i ↦ i == 1 || i == 2
    let β₂ : Fin 4 → Bool := fun i ↦ i == 2 || i == 3
    let β₃ : Fin 4 → Bool := fun i ↦ i == 0 || i == 1
    hammingWeight β₁ = 2 ∧ zeroWeight β₁ = 2 ∧
    hammingWeight β₂ = 2 ∧ hammingWeight β₃ = 2 ∧
    (O.filter (fun p ↦ (β₁ p.1, β₁ p.2) = (false, true))).card = 2 ∧
    (O.filter (fun p ↦ (β₂ p.1, β₂ p.2) = (false, true))).card = 4 ∧
    (O.filter (fun p ↦ (β₃ p.1, β₃ p.2) = (false, true))).card = 0 ∧
    (¬ ∃ lam : ℕ, (O.filter (fun p ↦ (β₁ p.1, β₁ p.2) = (false, true))).card =
      Nat.choose (hammingWeight β₁) 1 * Nat.choose (zeroWeight β₁) 1 * lam) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨lam, hlam⟩
  have h1 : (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) |>.filter
      (fun p ↦ ((fun i : Fin 4 ↦ i == 1 || i == 2) p.1,
        (fun i : Fin 4 ↦ i == 1 || i == 2) p.2) = (false, true))).card = 2 := by decide
  have h2 : Nat.choose (hammingWeight (fun i : Fin 4 ↦ i == 1 || i == 2)) 1 *
      Nat.choose (zeroWeight (fun i : Fin 4 ↦ i == 1 || i == 2)) 1 = 4 := by decide
  change (Finset.univ.filter (fun p : Fin 4 × Fin 4 ↦ p.1 < p.2) |>.filter
      (fun p ↦ ((fun i : Fin 4 ↦ i == 1 || i == 2) p.1,
        (fun i : Fin 4 ↦ i == 1 || i == 2) p.2) = (false, true))).card =
      Nat.choose (hammingWeight (fun i : Fin 4 ↦ i == 1 || i == 2)) 1 *
        Nat.choose (zeroWeight (fun i : Fin 4 ↦ i == 1 || i == 2)) 1 * lam at hlam
  rw [h1, h2] at hlam
  omega

/-- Public Case-1 counterexample to the `n = 1` boundary case of `thm:mainSupportLowerBound`
(`arxiv_version.tex:545`): for every `m > 3`, the single-input circuit `C` on `n = 1` variable is
rigid and `Sym_1`-symmetric, has `maxSup(C) = 0 < (1 / m)^(1 / r)`, and computes `AND_1`. -/
theorem thm_mainSupportLowerBound_n1_counterexample {m : ℕ} (hm : 3 < m) :
    ∃ (C : ModCircuit m 1) (hsym : C.IsSymmetric ⊤) (hrig : C.IsRigid),
      (∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g)) ∧
      (maxSup C hsym hrig : ℝ) <
        ((1 : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / (m.primeFactors.card : ℝ)) ∧
      C.Computes (andFun 1) := by
  let C : ModCircuit m 1 :=
    { numInternal := 0
      root := Sum.inl 0
      accept := Fin.elim0
      mult := fun _ j ↦ Fin.elim0 j
      acyclic := by
        refine Subrelation.wf (r := fun _ _ ↦ False) ?_ (WellFounded.intro fun _ ↦
          Acc.intro _ (fun _ h ↦ False.elim h))
        intro u v h
        cases v with
        | inl _ => exact h
        | inr j => exact Fin.elim0 j }
  have hsym : C.IsSymmetric ⊤ := by
    rw [ModCircuit.isSymmetric_iff]
    intro π _
    have hπ1 : π = 1 := Subsingleton.elim π 1
    subst hπ1
    exact ⟨1, map_one _⟩
  have hrig : C.IsRigid := by
    rw [ModCircuit.isRigid_iff]
    intro σ₁ σ₂ _
    apply Subtype.ext
    apply Equiv.Perm.ext
    rintro (i | j)
    · have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rw [(ModCircuit.isAut_of_mem_autGroup σ₁.2).map_root,
        (ModCircuit.isAut_of_mem_autGroup σ₂.2).map_root]
    · exact Fin.elim0 j
  have hsup0 : ∀ g : C.Gate, IsSupport (C.gateStab ⊤ hsym hrig g) ∅ := by
    intro g
    rw [isSupport_iff]
    intro π _
    have hπ1 : π = 1 := Subsingleton.elim π 1
    subst hπ1
    exact (C.gateStab ⊤ hsym hrig g).one_mem
  have hsmall : ∀ g : C.Gate, HasSmallSupport (C.gateStab ⊤ hsym hrig g) := fun g ↦
    hasSmallSupport_iff.mpr ⟨∅, hsup0 g, by simp⟩
  have hmax0 : maxSup C hsym hrig = 0 := by
    apply Nat.eq_zero_of_le_zero
    rw [maxSup_le_iff]
    intro g
    have hsub : gateSupport C hsym hrig g ⊆ ∅ := by
      rw [gateSupport_eq]
      exact minSupport_subset_of_isSupport (hsup0 g) (by simp)
    rw [Finset.subset_empty.mp hsub]
    simp
  refine ⟨C, hsym, hrig, hsmall, ?_, ?_⟩
  · rw [hmax0, Nat.cast_zero]
    positivity
  · rw [C.computes_iff]
    intro x
    rw [C.eval_eq]
    change C.evalGate x (Sum.inl 0) = andFun 1 x
    rw [C.evalGate_inl, Bool.eq_iff_iff, andFun_eq_true_iff]
    exact ⟨fun h i ↦ by fin_cases i; exact h, fun h ↦ h 0⟩

end SourceCounterexamples

end Papers.arxiv_2604_04760

end
