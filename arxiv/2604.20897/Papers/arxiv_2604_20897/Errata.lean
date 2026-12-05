module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elija Perrier, "Watts-per-Intelligence Part
   II: Algorithmic Catalysis", arXiv:2604.20897 (v2), https://arxiv.org/abs/2604.20897v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20897.CompositionAndExamples

/-!
# Errata Counterexamples and Repaired Statements for `arXiv:2604.20897v2`

This module provides compiling Lean 4 counterexamples on genuine `CompSystem`, `Substrate`,
`TaskClass CNFFormula`, `ReversibleAdaptationSim`, and `Computability.prefixComplexity`
carriers for the two repairable source discrepancies identified in Elija Perrier,
*"Watts-per-Intelligence Part II: Algorithmic Catalysis"* (`arXiv:2604.20897v2`), together with
their sharp repaired statements:

1. **Theorem 4 (`\label{thm:composition}`, `samplepaper.tex` lines 685–690)**: the unqualified
   independent-stage additive bound $\eta_{1\circ 2} \ge \eta_1 + \eta_2 - c_U$ under
   $\Hw_2$ refining $\Hw_1$ and $\MutInfo(\descop(\Hw_1) : \descop(\Hw_2) \mid \sigma(\Class)) =
   O(1)$ fails on a full `IsAlgorithmicCatalyst` chain $\Sys_0 \to \Sys_1 \to \Sys_2$ over an
   infinite affine-SAT class `TaskClass CNFFormula` whenever $\Hw_1 = \Hw_2$ already
   compresses $\sigma(\Class)$ to $O(1)$. The sharp repair replaces conditional independence given
   $\sigma$ with non-overlapping conditional information gain
   $K_U(\sigma \mid \descop(\Hw_1)) - K_U(\sigma \mid \descop(\Hw_2)) \ge \eta_2 - c_2$.
2. **Lemma 2 (`\label{lem:zurek-bennett}`, Equation (10) `\label{eq:zurek-bennett}`,
   `samplepaper.tex` lines 470, 527–534)**: marginal uninformativeness of $S_0$ about
   $\sigma(\Class)$ does not imply the chain-rule step
   $\MutInfo(\mathcal{D} : \sigma(\Class) \mid S_0) \le \MutInfo(\mathcal{D} : \sigma(\Class)) +
   O(\log)$ nor the zero-erasure impossibility of installing $\sigma(\Class)$: via the bijective
   involution $(S_0, \mathcal{D}) \mapsto (S_0 \oplus \mathcal{D}, \mathcal{D})$ ($\Herase = 0$),
   there exist equal-length $n$-bit strings $(S_0, \mathcal{D}, \sigma)$ with logarithmic marginal
   mutual informations $\MutInfo(S_0 : \sigma), \MutInfo(\mathcal{D} : \sigma) \le 2\log_2 n +
   O(1)$ yet linear conditional mutual information $\MutInfo(\mathcal{D} : \sigma \mid S_0) \ge
   n - O(1)$ and post-adaptation mutual information $\MutInfo(S : \sigma) \ge n - O(1)$. The
   sharp repair is conditional uninformativeness
   $K_U(\sigma \mid \mathcal{D}) \le K_U(\sigma \mid \langle S_0, \mathcal{D} \rangle) + c_0$
   (implied automatically by a low-complexity blank initial state $K_U(S_0) \le c_0$).

## Main declarations

- `Papers.arxiv_2604_20897.exists_composition_additive_eta_counterexample`,
  `Papers.arxiv_2604_20897.composition_additive_eta_repaired`: Theorem 4 counterexample on a
  full `IsAlgorithmicCatalyst` chain over `TaskClass CNFFormula` and sharp repair.
- `Papers.arxiv_2604_20897.xorBits`, `Papers.arxiv_2604_20897.xorAdaptationSim`,
  `Papers.arxiv_2604_20897.xorAdaptation_involutive`,
  `Papers.arxiv_2604_20897.exists_lemma2_xor_counterexample`,
  `Papers.arxiv_2604_20897.exists_lemma2_xor_gap_arbitrarily_large`,
  `Papers.arxiv_2604_20897.lemma2_repaired`: Lemma 2 XOR / one-time-pad counterexample and
  sharp repair.
-/

public section

namespace Papers.arxiv_2604_20897

open Computability
open scoped KolmogorovComplexity

/-! ### Section 1: Theorem 4 Counterexample on a Full Affine-SAT Catalyst Chain -/

section CompositionErratum

/-- Explicit counterexample to the unqualified additive bound
$\eta_{1\circ 2} \ge \eta_1 + \eta_2 - c_U$ in Theorem 4 (`\label{thm:composition}`,
`samplepaper.tex` lines 685–690) on a genuine, non-degenerate, infinite `TaskClass CNFFormula`
and a full two-stage `IsAlgorithmicCatalyst` chain $\Sys_0 \to \Sys_1 \to \Sys_2$:
for every prescribed constant $c_0 \in \mathbb{N}$, there exist an infinite $1$-dimensional
affine-SAT class $\Class_{n, V}$ ($n \ge 2$), distinct systems $\Sys_0, \Sys_1, \Sys_2$ with
$\Hw_{\mathrm{exec},1} = \Hw_{\mathrm{exec},2}$ encoding $\sigma(\Class_{n,V})$, and $\eta > 0$
such that:
1. both $\Sys_0 \to \Sys_1$ and $\Sys_1 \to \Sys_2$ satisfy `IsAlgorithmicCatalyst` on
   $\Class_{n, V}$ (with exact zero-reconfiguration restoration and speed-ups $\Gamma_1 = \Gamma_2
   = 2$);
2. $\Hw_{\mathrm{exec},2}$ refines $\Hw_{\mathrm{exec},1}$ with overhead `prefixSelfConst`;
3. conditional mutual information
   $\MutInfo(\descop(\Hw_{\mathrm{exec},2}) : \descop(\Hw_{\mathrm{exec},1}) \mid \sigma(\Class))$
   is uniformly $O(1)$ in $[-\mathrm{prefixFstPairConst}, \mathrm{prefixSelfConst}]$;
4. yet $\MutInfo(\descop(\Hw_{\mathrm{exec},2}) : \sigma(\Class)) < \eta + \eta - c_0$. -/
theorem exists_composition_additive_eta_counterexample (c₀ : ℕ) :
    ∃ (n : ℕ) (V : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
      (offset : Fin n → Bool) (basis : Fin 1 → Fin n → Bool)
      (Sys₀ Sys₁ Sys₂ : CompSystem)
      (N : CompSystem → Finset CNFFormula → ℝ)
      (Spost : List Bool) (η : ℝ),
      1 < n ∧
      Module.finrank (ZMod 2) V.direction = 1 ∧
      0 < η ∧
      IsAlgorithmicCatalyst (affineSATTaskClass V offset basis)
        Sys₀ Sys₁ (fun _ _ ↦ 1) N Spost 0 0 1 1 η ∧
      IsAlgorithmicCatalyst (affineSATTaskClass V offset basis)
        Sys₁ Sys₂ (fun _ _ ↦ 1) N Spost 0 0 1 1 η ∧
      RefinesSubstrate Sys₂.execSubstrate Sys₁.execSubstrate prefixSelfConst ∧
      -(prefixFstPairConst : ℝ) ≤
        prefixMutualInfoCondReal Sys₂.execSubstrate.desc Sys₁.execSubstrate.desc
          (affineSATTaskClass V offset basis).descriptor ∧
      prefixMutualInfoCondReal Sys₂.execSubstrate.desc Sys₁.execSubstrate.desc
        (affineSATTaskClass V offset basis).descriptor ≤ (prefixSelfConst : ℝ) ∧
      prefixMutualInfoReal Sys₂.execSubstrate.desc
        (affineSATTaskClass V offset basis).descriptor < η + η - (c₀ : ℝ) := by
  classical
  let r : ℕ := 2 * prefixSelfConst + c₀ + 1
  let S : Finset (List Bool) := (finite_prefixComplexity_le r).toFinset
  let M : ℕ := S.sup List.length + 1
  let n : ℕ := max 2 M
  have hn_gt1 : 1 < n := lt_of_lt_of_le (by norm_num) (le_max_left 2 M)
  have hn_pos : 0 < n := lt_trans zero_lt_one hn_gt1
  let offset : Fin n → Bool := fun _ ↦ false
  let basis : Fin 1 → Fin n → Bool := fun _ i ↦ decide (i.1 = 0)
  let bvec : Fin n → ZMod 2 := assignToVec (basis 0)
  let V : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
    AffineSubspace.mk' 0 (Submodule.span (ZMod 2) {bvec})
  let x₀ : Fin n := ⟨0, hn_pos⟩
  have hbvec_ne : bvec ≠ 0 := by
    intro h0
    have hval := congrArg (fun f ↦ f x₀) h0
    simp [bvec, basis, assignToVec_apply, boolToZMod2_def, x₀] at hval
  have hDir : V.direction = Submodule.span (ZMod 2) {bvec} := by simp [V]
  have hV_dim : Module.finrank (ZMod 2) V.direction = 1 := by
    rw [hDir, finrank_span_singleton hbvec_ne]
  let cls : CNFFormula :=
    (List.finRange n).filterMap fun i ↦
      if i.1 = 0 then none else some [(i.1, false), (i.1, false), (i.1, false)]
  have hcls_three : IsThreeSATOn n cls := by
    rw [isThreeSATOn_iff]
    intro c hc
    simp only [cls, List.mem_filterMap, List.mem_finRange, true_and] at hc
    rcases hc with ⟨i, hi⟩
    split_ifs at hi with h0
    cases hi
    refine ⟨rfl, fun lit hlit ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hlit
    rcases hlit with rfl | rfl | rfl <;> exact i.isLt
  have hΦ_match : MatchesAffineSubspace V cls := by
    rw [matchesAffineSubspace_iff]
    refine ⟨hcls_three, fun τ ↦ ?_⟩
    have hsat_iff : CNFFormula.Satisfies (finAssignToNat τ) cls ↔
        ∀ i : Fin n, i.1 ≠ 0 → τ i = false := by
      rw [CNFFormula.satisfies_iff]
      simp only [cls, List.mem_filterMap, List.mem_finRange, true_and]
      constructor
      · intro h i hi
        have hc := h [(i.1, false), (i.1, false), (i.1, false)] ⟨i, by simp [hi]⟩
        simp only [Clause.satisfies_iff, Literal.satisfies_iff, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_left, or_self] at hc
        rwa [finAssignToNat_lt τ i.isLt] at hc
      · rintro h c ⟨i, hi⟩
        split_ifs at hi with h0
        cases hi
        rw [Clause.satisfies_iff]
        refine ⟨(i.1, false), by simp, ?_⟩
        rw [Literal.satisfies_iff, finAssignToNat_lt τ i.isLt]
        exact h i h0
    rw [hsat_iff]
    have hV_iff : assignToVec τ ∈ V ↔ ∀ i : Fin n, i.1 ≠ 0 → τ i = false := by
      simp only [V, AffineSubspace.mem_mk', vsub_eq_sub, sub_zero,
        Submodule.mem_span_singleton]
      constructor
      · rintro ⟨a, ha⟩ i hi
        have hi0 := congrFun ha i
        simp only [Pi.smul_apply, smul_eq_mul, bvec, assignToVec_apply, basis] at hi0
        have hbi : boolToZMod2 (decide (i.1 = 0)) = 0 := by simp [hi, boolToZMod2_def]
        rw [hbi, mul_zero] at hi0
        cases hτi : τ i
        · rfl
        · rw [hτi] at hi0
          simp [boolToZMod2_def] at hi0
      · intro h
        refine ⟨boolToZMod2 (τ x₀), ?_⟩
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, bvec, assignToVec_apply, basis]
        by_cases h0 : i.1 = 0
        · have hi_eq : i = x₀ := Fin.ext h0
          subst hi_eq
          have hdec : decide ((x₀ : ℕ) = 0) = true := decide_eq_true h0
          rw [hdec]
          simp only [boolToZMod2_def, ↓reduceIte, mul_one]
        · have hτi := h i h0
          simp [hτi, h0, boolToZMod2_def]
    exact hV_iff.symm
  let C := affineSATTaskClass V offset basis
  have hInf : C.instances.Infinite := affineSATTaskClass_infinite V offset basis hn_pos hΦ_match
  let desc := encodeAffineBasis n 1 offset basis
  have hCdesc : C.descriptor = desc := affineSATTaskClass_descriptor V offset basis
  have hgt : r < prefixComplexity desc := by
    have hraw_len := length_rawAffineBasis n 1 offset basis
    have hlen_ge : 2 * M ≤ desc.length := by
      rw [show desc = encodeAffineBasis n 1 offset basis from rfl, encodeAffineBasis_def,
        length_selfDelim, hraw_len]
      omega
    have hnot : desc ∉ S := by
      intro hmem
      have hle : desc.length ≤ S.sup List.length := Finset.le_sup (f := List.length) hmem
      omega
    have hnot_set : desc ∉ {x : List Bool | prefixComplexity x ≤ r} := by
      simpa [S, Set.Finite.mem_toFinset] using hnot
    exact Nat.lt_of_not_ge hnot_set
  have hgtReal : (2 * (prefixSelfConst : ℝ) + (c₀ : ℝ) + 1) ≤ (prefixComplexity desc : ℝ) := by
    have h1 : 2 * prefixSelfConst + c₀ + 1 ≤ prefixComplexity desc := le_of_lt hgt
    exact_mod_cast h1
  let η : ℝ := (prefixComplexity desc : ℝ) - (prefixSelfConst : ℝ)
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let H : Substrate := ⟨desc, 1, le_rfl⟩
  let Sys₀ : CompSystem := ⟨⟨[], []⟩, ⟨[], 1, le_rfl⟩, H⟩
  let Sys₁ : CompSystem := ⟨⟨[false], desc⟩, H, H⟩
  let Sys₂ : CompSystem := ⟨⟨[true], desc⟩, H, H⟩
  let N : CompSystem → Finset CNFFormula → ℝ := fun Sys T ↦
    if Sys.alg.code = [true] then (T.card : ℝ)
    else if Sys.alg.code = [false] then 2 * (T.card : ℝ)
    else 4 * (T.card : ℝ)
  have hN₀ : ∀ T : Finset CNFFormula, N Sys₀ T = 4 * (T.card : ℝ) := fun T ↦ by
    simp [N, Sys₀]
  have hN₁ : ∀ T : Finset CNFFormula, N Sys₁ T = 2 * (T.card : ℝ) := fun T ↦ by
    simp [N, Sys₁]
  have hN₂ : ∀ T : Finset CNFFormula, N Sys₂ T = (T.card : ℝ) := fun T ↦ by
    simp [N, Sys₂]
  have hSelfReal : (prefixComplexityCond desc desc : ℝ) ≤ (prefixSelfConst : ℝ) := by
    exact_mod_cast prefixComplexityCond_self_le desc
  have hFstReal : (prefixComplexityCond desc (pairStrings desc desc) : ℝ) ≤
      (prefixFstPairConst : ℝ) := by
    exact_mod_cast prefixComplexityCond_fst_pairStrings_le desc desc
  have hCat₁ : IsAlgorithmicCatalyst C Sys₀ Sys₁ (fun _ _ ↦ 1) N desc 0 0 1 1 η := by
    refine ⟨?_, (HasBoundedReconfiguration.zero_iff Sys₁ desc 0 1).mpr ⟨rfl, le_rfl⟩, ?_⟩
    · refine ⟨fun _ _ ↦ rfl, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
      · rw [hN₁]
        have hk : (0 : ℝ) < (T.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (isClassTask_iff.mp hT).1)
        linarith
      · rw [hN₁, hN₀]
        have hk : (0 : ℝ) < (T.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (isClassTask_iff.mp hT).1)
        linarith
    · refine ⟨hInf, one_pos, hη_pos, ?_, ?_⟩
      · have : (unboundedTasksFilter C).NeBot := unboundedTasksFilter_neBot hInf
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_isClassTask_unboundedTasksFilter C] with T' hT'
        rw [hN₀, hN₁, speedupFactor_def]
        have hk : (T'.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr (isClassTask_iff.mp hT').1))
        have hEq : (4 * (T'.card : ℝ)) / (2 * (T'.card : ℝ)) = 2 := by field_simp; ring
        rw [hEq]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · rw [hCdesc]
        change (prefixComplexityCond desc desc : ℝ) ≤ (prefixComplexity desc : ℝ) - η
        dsimp [η]; linarith
  have hCat₂ : IsAlgorithmicCatalyst C Sys₁ Sys₂ (fun _ _ ↦ 1) N desc 0 0 1 1 η := by
    refine ⟨?_, (HasBoundedReconfiguration.zero_iff Sys₂ desc 0 1).mpr ⟨rfl, le_rfl⟩, ?_⟩
    · refine ⟨fun _ _ ↦ rfl, fun T hT ↦ ?_, fun T hT ↦ ?_⟩
      · rw [hN₂]
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr (isClassTask_iff.mp hT).1)
      · rw [hN₂, hN₁]
        have hk : (0 : ℝ) < (T.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (isClassTask_iff.mp hT).1)
        linarith
    · refine ⟨hInf, one_pos, hη_pos, ?_, ?_⟩
      · have : (unboundedTasksFilter C).NeBot := unboundedTasksFilter_neBot hInf
        refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
        filter_upwards [eventually_isClassTask_unboundedTasksFilter C] with T' hT'
        rw [hN₁, hN₂, speedupFactor_def]
        have hk : (T'.card : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.card_pos.mpr (isClassTask_iff.mp hT').1))
        have hEq : (2 * (T'.card : ℝ)) / (T'.card : ℝ) = 2 := by field_simp
        rw [hEq]
        exact EReal.coe_le_coe_iff.mpr (by norm_num)
      · rw [hCdesc]
        change (prefixComplexityCond desc desc : ℝ) ≤ (prefixComplexity desc : ℝ) - η
        dsimp [η]; linarith
  refine ⟨n, V, offset, basis, Sys₀, Sys₁, Sys₂, N, desc, η,
    hn_gt1, hV_dim, hη_pos, hCat₁, hCat₂, refinesSubstrate_refl H, ?_, ?_, ?_⟩
  · rw [prefixMutualInfoCondReal_def, affineSATTaskClass_descriptor]
    change -(prefixFstPairConst : ℝ) ≤
      (prefixComplexityCond desc desc : ℝ) - (prefixComplexityCond desc (pairStrings desc desc) : ℝ)
    have h0 : (0 : ℝ) ≤ (prefixComplexityCond desc desc : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [prefixMutualInfoCondReal_def, affineSATTaskClass_descriptor]
    change (prefixComplexityCond desc desc : ℝ) -
      (prefixComplexityCond desc (pairStrings desc desc) : ℝ) ≤ (prefixSelfConst : ℝ)
    have h0 : (0 : ℝ) ≤ (prefixComplexityCond desc (pairStrings desc desc) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [prefixMutualInfoReal_def, affineSATTaskClass_descriptor]
    change (prefixComplexity desc : ℝ) - (prefixComplexityCond desc desc : ℝ) < η + η - (c₀ : ℝ)
    have h0 : (0 : ℝ) ≤ (prefixComplexityCond desc desc : ℝ) := Nat.cast_nonneg _
    dsimp [η]
    linarith

/-- Repaired additive bound for Theorem 4: when stage 1 encodes
$\eta_1 - c_1$ bits about $\sigma(\Class)$ and stage 2 contributes an additional
$\eta_2 - c_2$ bits conditioned on stage 1,
$\MutInfo(\descop(\Hw_2) : \sigma(\Class)) \ge \eta_1 + \eta_2 - (c_1 + c_2)$. -/
theorem composition_additive_eta_repaired {α : Type*} (C : TaskClass α)
    (H₁ H₂ : Substrate) {η₁ η₂ c₁ c₂ : ℝ}
    (hStage₁ : η₁ - c₁ ≤ prefixMutualInfoReal H₁.desc C.descriptor)
    (hGain₂ : η₂ - c₂ ≤
      (prefixComplexityCond C.descriptor H₁.desc : ℝ) -
        (prefixComplexityCond C.descriptor H₂.desc : ℝ)) :
    η₁ + η₂ - (c₁ + c₂) ≤ prefixMutualInfoReal H₂.desc C.descriptor :=
  composition_eta_ge_add_of_condGain C H₁ H₂ hStage₁ hGain₂

end CompositionErratum

/-! ### Section 2: Lemma 2 One-Time-Pad / XOR Counterexample & Sharp Repair -/

section Lemma2Erratum

/-- Bitwise XOR on binary strings (`List.zipWith xor`). -/
def xorBits (x y : List Bool) : List Bool :=
  List.zipWith xor x y

/-- Definitional expansion of `xorBits`. -/
lemma xorBits_def (x y : List Bool) : xorBits x y = List.zipWith xor x y := by
  rfl

/-- Length of `xorBits x y` is `min x.length y.length`. -/
lemma length_xorBits (x y : List Bool) : (xorBits x y).length = min x.length y.length := by
  rw [xorBits_def, List.length_zipWith]

/-- On equal-length binary strings, `xorBits (xorBits x y) y = x`. -/
theorem xorBits_xorBits_right {x y : List Bool} (h : x.length = y.length) :
    xorBits (xorBits x y) y = x := by
  rw [xorBits_def, xorBits_def]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [h]
  · simp only [List.getElem_zipWith]
    cases x[i] <;> cases y[i] <;> rfl

/-- Commutativity of `xorBits`. -/
theorem xorBits_comm (x y : List Bool) : xorBits x y = xorBits y x := by
  rw [xorBits_def, xorBits_def]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [Nat.min_comm]
  · simp only [List.getElem_zipWith]
    exact Bool.xor_comm _ _

/-- Index-based equivalent characterization of `xorBits`, used to establish primitive recursiveness
cleanly. -/
private lemma xorBits_eq_range_map (x y : List Bool) :
    xorBits x y =
      (List.range (min x.length y.length)).map
        (fun i ↦ xor ((x[i]?).getD false) ((y[i]?).getD false)) := by
  rw [xorBits_def]
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp
  · simp only [List.length_zipWith, lt_min_iff] at hi₁
    simp [List.getElem_zipWith, hi₁.1, hi₁.2]

private lemma primrec_xorBits : Primrec fun p : List Bool × List Bool ↦ xorBits p.1 p.2 := by
  have hMin : Primrec fun p : List Bool × List Bool ↦ min p.1.length p.2.length := by
    have hLe : PrimrecPred fun p : List Bool × List Bool ↦ p.1.length ≤ p.2.length :=
      Primrec.nat_le.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd)
    have hIte : Primrec fun p : List Bool × List Bool ↦
        if p.1.length ≤ p.2.length then p.1.length else p.2.length :=
      Primrec.ite hLe (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
    have hEq : (fun p : List Bool × List Bool ↦
        if p.1.length ≤ p.2.length then p.1.length else p.2.length) =
        fun p : List Bool × List Bool ↦ min p.1.length p.2.length := by
      funext p
      exact Nat.min_def.symm
    rwa [hEq] at hIte
  have hRange : Primrec fun p : List Bool × List Bool ↦ List.range (min p.1.length p.2.length) :=
    Primrec.list_range.comp hMin
  have hGetD : Primrec fun o : Option Bool ↦ o.getD false := by
    have hSome : Primrec₂ fun (_ : Option Bool) (b : Bool) ↦ b := Primrec.snd
    have h := Primrec.option_casesOn Primrec.id (Primrec.const false) hSome
    have hEq : (fun o : Option Bool ↦ Option.casesOn (id o) false fun b ↦ b) =
        fun o : Option Bool ↦ o.getD false := by
      funext o; cases o <;> rfl
    rwa [hEq] at h
  have hXor : Primrec fun b : Bool × Bool ↦ xor b.1 b.2 := by
    have h := Primrec.cond Primrec.fst (Primrec.not.comp Primrec.snd) Primrec.snd
    have hEq : (fun b : Bool × Bool ↦ bif b.1 then !b.2 else b.2) =
        fun b : Bool × Bool ↦ xor b.1 b.2 := by
      funext ⟨a, b⟩; cases a <;> cases b <;> rfl
    rwa [hEq] at h
  have hElem : Primrec₂ fun (p : List Bool × List Bool) (i : ℕ) ↦
      xor ((p.1[i]?).getD false) ((p.2[i]?).getD false) := by
    have h1 : Primrec fun q : (List Bool × List Bool) × ℕ ↦ (q.1.1[q.2]?).getD false :=
      hGetD.comp (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    have h2 : Primrec fun q : (List Bool × List Bool) × ℕ ↦ (q.1.2[q.2]?).getD false :=
      hGetD.comp (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    exact hXor.comp (Primrec.pair h1 h2)
  have hMap := Primrec.list_map hRange hElem
  have hEq : (fun p : List Bool × List Bool ↦
      (List.range (min p.1.length p.2.length)).map
        fun i ↦ xor ((p.1[i]?).getD false) ((p.2[i]?).getD false)) =
      fun p : List Bool × List Bool ↦ xorBits p.1 p.2 := by
    funext p
    exact (xorBits_eq_range_map p.1 p.2).symm
  rwa [hEq] at hMap

/-- Primitive-recursive one-time-pad / XOR reversible adaptation simulator
$\tilde{\mathcal{A}}(S_0, \mathcal{D}, \mathrm{adv}) = S_0 \oplus \mathcal{D}$ (ignoring
$\mathrm{adv}$, requiring zero logical erasures $\Herase = 0$). -/
def xorAdaptationSim : ReversibleAdaptationSim where
  simFn := fun S₀ D _ ↦ xorBits S₀ D
  primrec_simFn := primrec_xorBits.comp Primrec.fst

/-- Definitional expansion of `xorAdaptationSim.simFn`. -/
lemma xorAdaptationSim_simFn (S₀ D adv : List Bool) :
    xorAdaptationSim.simFn S₀ D adv = xorBits S₀ D := by
  rfl

/-- Reversibility (exact involution / bijection, $\Herase = 0$) of the full XOR adaptation map
$(S_0, \mathcal{D}) \mapsto (S_0 \oplus \mathcal{D}, \mathcal{D})$ on equal-length bitstrings. -/
theorem xorAdaptation_involutive {x y : List Bool} (h : x.length = y.length) :
    let F : List Bool × List Bool → List Bool × List Bool := fun p ↦ (xorBits p.1 p.2, p.2)
    F (F (x, y)) = (x, y) := by
  intro F
  dsimp [F]
  rw [xorBits_xorBits_right h]

private lemma card_filter_prefixComplexityCond_le (W : Finset (List Bool)) (y : List Bool)
    (r : ℕ) :
    (W.filter fun x ↦ prefixComplexityCond x y ≤ r).card ≤ 2 ^ r := by
  classical
  let T : Finset (List Bool) := (finite_prefixComplexityCond_le y r).toFinset
  have hSub : (W.filter fun x ↦ prefixComplexityCond x y ≤ r) ⊆ T := by
    intro x hx
    rw [Set.Finite.mem_toFinset]
    exact (Finset.mem_filter.mp hx).2
  have hCardLe : (W.filter fun x ↦ prefixComplexityCond x y ≤ r).card ≤ T.card :=
    Finset.card_le_card hSub
  have hTEq : T.card = Nat.card {x : List Bool | prefixComplexityCond x y ≤ r} := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ (finite_prefixComplexityCond_le y r)]
  exact hCardLe.trans (hTEq ▸ card_prefixComplexityCond_le y r)

/-- **Lemma 2 (`\label{lem:zurek-bennett}`, Equation (10) `\label{eq:zurek-bennett}`,
`samplepaper.tex` lines 470, 527–534) XOR / one-time-pad counterexample**: for every $n \ge 3$,
there exist equal-length $n$-bit strings $S_0, \sigma \in \{0, 1\}^n$ and
$\mathcal{D} := S_0 \oplus \sigma \in \{0, 1\}^n$ such that:
1. the bijective involution $(S_0, \mathcal{D}) \mapsto (S_0 \oplus \mathcal{D}, \mathcal{D})$
   (`xorAdaptationSim`, zero logical erasures $\Herase = 0$, empty advice `[]`) outputs
   $S = \sigma$ exactly;
2. both marginal mutual informations are at most logarithmic:
   $\MutInfo(S_0 : \sigma) \le 2\lfloor \log_2 n \rfloor + c_{\mathrm{log}} + 2$ and
   $\MutInfo(\mathcal{D} : \sigma) \le 2\lfloor \log_2 n \rfloor + c_{\mathrm{log}} + 2$;
3. yet the post-adaptation mutual information is linear:
   $\MutInfo(S : \sigma) \ge (n - 2) - c_{\mathrm{self}}$, and the conditional mutual information
   of `samplepaper.tex` line 530 is also linear:
   $\MutInfo(\mathcal{D} : \sigma \mid S_0) \ge (n - 2) - (c_{\mathrm{xor}} + K_U([]) +
   c_{\mathrm{drop}})$. -/
theorem exists_lemma2_xor_counterexample (n : ℕ) (hn : 3 ≤ n) :
    ∃ (S₀ D σ : List Bool),
      S₀.length = n ∧ D.length = n ∧ σ.length = n ∧
      xorAdaptationSim.simFn S₀ D [] = σ ∧
      prefixMutualInfoReal S₀ σ ≤
        2 * (Nat.log2 n : ℝ) + (prefixLogConst : ℝ) + 2 ∧
      prefixMutualInfoReal D σ ≤
        2 * (Nat.log2 n : ℝ) + (prefixLogConst : ℝ) + 2 ∧
      ((n - 2 : ℕ) : ℝ) - (prefixSelfConst : ℝ) ≤ prefixMutualInfoReal σ σ ∧
      ((n - 2 : ℕ) : ℝ) -
        ((xorAdaptationSim.simConst + prefixComplexity [] + prefixDropCondConst : ℕ) : ℝ) ≤
        prefixMutualInfoCondReal D σ S₀ := by
  classical
  let W : Finset (List Bool) := stringsOfLength n
  let A : Finset (List Bool × List Bool) := W ×ˢ W
  let B₁ : Finset (List Bool × List Bool) := A.filter fun p ↦ prefixComplexity p.2 ≤ n - 3
  let B₂ : Finset (List Bool × List Bool) := A.filter fun p ↦ prefixComplexityCond p.2 p.1 ≤ n - 3
  let B₃ : Finset (List Bool × List Bool) :=
    A.filter fun p ↦ prefixComplexityCond p.2 (xorBits p.1 p.2) ≤ n - 3
  have hWcard : W.card = 2 ^ n := card_stringsOfLength n
  have hAcard : A.card = 2 ^ n * 2 ^ n := by
    rw [Finset.card_product, hWcard]
  have hB₁ : B₁.card ≤ 2 ^ n * 2 ^ (n - 3) := by
    have hEq : B₁ = W ×ˢ (W.filter fun σ ↦ prefixComplexity σ ≤ n - 3) := by
      ext ⟨s, t⟩
      simp only [B₁, A, Finset.mem_product, Finset.mem_filter]
      tauto
    rw [hEq, Finset.card_product, hWcard]
    have hF : (W.filter fun σ ↦ prefixComplexity σ ≤ n - 3).card ≤ 2 ^ (n - 3) := by
      have hEqF : (W.filter fun σ ↦ prefixComplexity σ ≤ n - 3) =
          W.filter fun x ↦ prefixComplexityCond x [] ≤ n - 3 := by
        ext x
        rw [Finset.mem_filter, Finset.mem_filter, prefixComplexityCond_nil]
      rw [hEqF]
      exact card_filter_prefixComplexityCond_le W [] (n - 3)
    exact Nat.mul_le_mul_left _ hF
  have hB₂ : B₂.card ≤ 2 ^ n * 2 ^ (n - 3) := by
    have hFiber : B₂.card = ∑ s ∈ W, (B₂.filter fun p ↦ p.1 = s).card :=
      Finset.card_eq_sum_card_fiberwise fun p hp ↦
        (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    rw [hFiber]
    calc ∑ s ∈ W, (B₂.filter fun p ↦ p.1 = s).card
        ≤ ∑ _s ∈ W, 2 ^ (n - 3) := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          have hSub : (B₂.filter fun p ↦ p.1 = s).image Prod.snd ⊆
              W.filter fun σ ↦ prefixComplexityCond σ s ≤ n - 3 := by
            intro σ hσ
            rcases Finset.mem_image.mp hσ with ⟨⟨s', σ'⟩, hp, rfl⟩
            have hp1 := Finset.mem_filter.mp hp
            have hp2 := Finset.mem_filter.mp hp1.1
            have hEqs : s' = s := hp1.2
            subst hEqs
            exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp2.1).2, hp2.2⟩
          have hInj : Set.InjOn Prod.snd
              ((B₂.filter fun p ↦ p.1 = s : Finset (List Bool × List Bool)) :
                Set (List Bool × List Bool)) := by
            intro p₁ hp₁ p₂ hp₂ hEq
            have h1 : p₁.1 = s := (Finset.mem_filter.mp hp₁).2
            have h2 : p₂.1 = s := (Finset.mem_filter.mp hp₂).2
            exact Prod.ext (h1.trans h2.symm) hEq
          rw [← Finset.card_image_of_injOn hInj]
          exact (Finset.card_le_card hSub).trans (card_filter_prefixComplexityCond_le W s (n - 3))
      _ = W.card * 2 ^ (n - 3) := by simp
      _ = 2 ^ n * 2 ^ (n - 3) := by rw [hWcard]
  have hB₃ : B₃.card ≤ 2 ^ n * 2 ^ (n - 3) := by
    let φ : List Bool × List Bool → List Bool × List Bool := fun p ↦ (xorBits p.1 p.2, p.2)
    have hInj : Set.InjOn φ (B₃ : Set _) := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have h1Len : p₁.1.length = p₁.2.length := by
        have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1
        rw [mem_stringsOfLength.mp hm.1, mem_stringsOfLength.mp hm.2]
      have h2Len : p₂.1.length = p₂.2.length := by
        have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1
        rw [mem_stringsOfLength.mp hm.1, mem_stringsOfLength.mp hm.2]
      have hInv₁ : φ (φ p₁) = p₁ := xorAdaptation_involutive h1Len
      have hInv₂ : φ (φ p₂) = p₂ := xorAdaptation_involutive h2Len
      rw [← hInv₁, hEq, hInv₂]
    have hSub : B₃.image φ ⊆ B₂ := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨⟨s, t⟩, hp, rfl⟩
      have hpF := Finset.mem_filter.mp hp
      have hm := Finset.mem_product.mp hpF.1
      have hs : s.length = n := mem_stringsOfLength.mp hm.1
      have ht : t.length = n := mem_stringsOfLength.mp hm.2
      have hXorMem : xorBits s t ∈ W := by
        rw [mem_stringsOfLength, length_xorBits, hs, ht, min_self]
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hXorMem, hm.2⟩, hpF.2⟩
    rw [← Finset.card_image_of_injOn hInj]
    exact (Finset.card_le_card hSub).trans hB₂
  have hUnion : (B₁ ∪ B₂ ∪ B₃).card < A.card := by
    have h1 : (B₁ ∪ B₂ ∪ B₃).card ≤ B₁.card + B₂.card + B₃.card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have h2 : 2 ^ n = 8 * 2 ^ (n - 3) := by
      have hExp : n = 3 + (n - 3) := by omega
      conv_lhs => rw [hExp, pow_add]
      norm_num
    have hPos : 0 < 2 ^ n * 2 ^ (n - 3) := Nat.mul_pos (pow_pos (by norm_num) _)
      (pow_pos (by norm_num) _)
    rw [hAcard]
    have hA8 : 2 ^ n * 2 ^ n = 8 * (2 ^ n * 2 ^ (n - 3)) := by
      calc 2 ^ n * 2 ^ n = 2 ^ n * (8 * 2 ^ (n - 3)) := by nth_rw 2 [h2]
        _ = 8 * (2 ^ n * 2 ^ (n - 3)) := by ring
    omega
  have hNonempty : (A \ (B₁ ∪ B₂ ∪ B₃)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hEmpty
    have hSub : A ⊆ B₁ ∪ B₂ ∪ B₃ := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
    exact not_lt_of_ge (Finset.card_le_card hSub) hUnion
  obtain ⟨⟨S₀, σ⟩, hMem⟩ := hNonempty
  have hInA := (Finset.mem_sdiff.mp hMem).1
  have hNotBad := (Finset.mem_sdiff.mp hMem).2
  have hS₀Len : S₀.length = n := mem_stringsOfLength.mp (Finset.mem_product.mp hInA).1
  have hσLen : σ.length = n := mem_stringsOfLength.mp (Finset.mem_product.mp hInA).2
  let D : List Bool := xorBits S₀ σ
  have hDLen : D.length = n := by rw [length_xorBits, hS₀Len, hσLen, min_self]
  have hSimEq : xorAdaptationSim.simFn S₀ D [] = σ := by
    rw [xorAdaptationSim_simFn]
    dsimp [D]
    rw [xorBits_comm S₀ (xorBits S₀ σ), xorBits_comm S₀ σ,
      xorBits_xorBits_right (hσLen.trans hS₀Len.symm)]
  have hNotB₁ : ¬ prefixComplexity σ ≤ n - 3 := fun h ↦
    hNotBad (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hInA, h⟩)))
  have hNotB₂ : ¬ prefixComplexityCond σ S₀ ≤ n - 3 := fun h ↦
    hNotBad (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hInA, h⟩)))
  have hNotB₃ : ¬ prefixComplexityCond σ D ≤ n - 3 := fun h ↦
    hNotBad (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hInA, h⟩))
  have hKσGe : n - 2 ≤ prefixComplexity σ := by omega
  have hKσS₀Ge : n - 2 ≤ prefixComplexityCond σ S₀ := by omega
  have hKσDGe : n - 2 ≤ prefixComplexityCond σ D := by omega
  have hKσLe : prefixComplexity σ ≤ n + 2 * Nat.log2 n + prefixLogConst := by
    have h := prefixComplexity_le_length_add_two_log_const σ
    rwa [hσLen] at h
  have hKσPairLe : prefixComplexityCond σ (pairStrings S₀ D) ≤
      xorAdaptationSim.simConst + prefixComplexity [] + prefixDropCondConst := by
    have hSim := xorAdaptationSim.prefixComplexityCond_simFn_le S₀ D []
    rw [hSimEq] at hSim
    have hDrop := prefixComplexityCond_le_prefixComplexity_add [] (pairStrings S₀ D)
    omega
  refine ⟨S₀, D, σ, hS₀Len, hDLen, hσLen, hSimEq, ?_, ?_, ?_, ?_⟩
  · rw [prefixMutualInfoReal_def]
    have h1 : (prefixComplexity σ : ℝ) ≤ (n : ℝ) + 2 * (Nat.log2 n : ℝ) + (prefixLogConst : ℝ) := by
      exact_mod_cast hKσLe
    have h2 : (n : ℝ) - 2 ≤ (prefixComplexityCond σ S₀ : ℝ) := by
      have hCast : ((n - 2 : ℕ) : ℝ) ≤ (prefixComplexityCond σ S₀ : ℝ) := by exact_mod_cast hKσS₀Ge
      have hSub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    linarith
  · rw [prefixMutualInfoReal_def]
    have h1 : (prefixComplexity σ : ℝ) ≤ (n : ℝ) + 2 * (Nat.log2 n : ℝ) + (prefixLogConst : ℝ) := by
      exact_mod_cast hKσLe
    have h2 : (n : ℝ) - 2 ≤ (prefixComplexityCond σ D : ℝ) := by
      have hCast : ((n - 2 : ℕ) : ℝ) ≤ (prefixComplexityCond σ D : ℝ) := by exact_mod_cast hKσDGe
      have hSub : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    linarith
  · rw [prefixMutualInfoReal_def]
    have h1 : ((n - 2 : ℕ) : ℝ) ≤ (prefixComplexity σ : ℝ) := by exact_mod_cast hKσGe
    have h2 : (prefixComplexityCond σ σ : ℝ) ≤ (prefixSelfConst : ℝ) := by
      exact_mod_cast prefixComplexityCond_self_le σ
    linarith
  · rw [prefixMutualInfoCondReal_def]
    have h1 : ((n - 2 : ℕ) : ℝ) ≤ (prefixComplexityCond σ S₀ : ℝ) := by exact_mod_cast hKσS₀Ge
    have h2 : (prefixComplexityCond σ (pairStrings S₀ D) : ℝ) ≤
        ((xorAdaptationSim.simConst + prefixComplexity [] + prefixDropCondConst : ℕ) : ℝ) := by
      exact_mod_cast hKσPairLe
    linarith

private lemma linear_lt_two_pow (a b : ℕ) : ∃ k : ℕ, 3 ≤ 2 ^ k ∧ a * k + b < 2 ^ k := by
  let k : ℕ := max 2 (2 * a + b + 4)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkGe : 2 * a + b + 4 ≤ k := le_max_right _ _
  have hPowGe3 : 3 ≤ 2 ^ k := by
    have h4 : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk2
    omega
  have hSq : ∀ m : ℕ, 4 ≤ m → m * m ≤ 2 ^ m := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm4 : m = 3
      · subst hm4; norm_num
      · have hmGe4 : 4 ≤ m := by omega
        have hPrev := ih hmGe4
        rw [pow_succ]
        nlinarith
  have hk4 : 4 ≤ k := by omega
  have hkk : k * k ≤ 2 ^ k := hSq k hk4
  refine ⟨k, hPowGe3, ?_⟩
  have hStrict : a * k + b < k * k := by nlinarith
  exact lt_of_lt_of_le hStrict hkk

/-- Arbitrarily large separation for the Lemma 2 (`\label{lem:zurek-bennett}`, Equation (10)
`\label{eq:zurek-bennett}`, `samplepaper.tex` lines 470, 527–534) XOR / one-time-pad
counterexample: for every prescribed logarithmic coefficient $C_1$ and additive constant $C_0$,
there exist $n \ge 3$ and $(S_0, \mathcal{D}, \sigma)$ of length $n$ with
`xorAdaptationSim.simFn S₀ D [] = σ` ($\Herase = 0$) and
$\MutInfo(S_0 : \sigma) \le 2\lfloor \log_2 n \rfloor + c_{\mathrm{log}} + 2$, yet:
1. $\MutInfo(\mathcal{D} : \sigma \mid S_0) > \MutInfo(\mathcal{D} : \sigma) + C_1 \log_2 n + C_0$
   (refuting `samplepaper.tex` line 530 even with arbitrary $O(\log n)$ slack); and
2. $\MutInfo(\sigma : \sigma) - \MutInfo(\mathcal{D} : \sigma) - (C_1 \log_2 n + C_0) > 0
   = \Herase$.
-/
theorem exists_lemma2_xor_gap_arbitrarily_large (C₁ C₀ : ℕ) :
    ∃ (n : ℕ) (S₀ D σ : List Bool),
      3 ≤ n ∧ S₀.length = n ∧ D.length = n ∧ σ.length = n ∧
      xorAdaptationSim.simFn S₀ D [] = σ ∧
      prefixMutualInfoReal S₀ σ ≤ 2 * (Nat.log2 n : ℝ) + (prefixLogConst : ℝ) + 2 ∧
      prefixMutualInfoReal D σ + (C₁ : ℝ) * (Nat.log2 n : ℝ) + (C₀ : ℝ) <
        prefixMutualInfoCondReal D σ S₀ ∧
      (0 : ℝ) < prefixMutualInfoReal σ σ - prefixMutualInfoReal D σ -
        ((C₁ : ℝ) * (Nat.log2 n : ℝ) + (C₀ : ℝ)) := by
  let cMax : ℕ := max prefixSelfConst
    (xorAdaptationSim.simConst + prefixComplexity [] + prefixDropCondConst)
  obtain ⟨k, hGe3, hBig⟩ := linear_lt_two_pow (C₁ + 2) (C₀ + prefixLogConst + cMax + 4)
  let n : ℕ := 2 ^ k
  obtain ⟨S₀, D, σ, hS₀, hD, hσ, hSim, hMS₀, hMD, hSelf, hCond⟩ :=
    exists_lemma2_xor_counterexample n hGe3
  have hLog : Nat.log2 n = k := Nat.log2_two_pow
  have hBigReal : ((C₁ + 2 : ℕ) : ℝ) * (k : ℝ) +
      ((C₀ + prefixLogConst + cMax + 4 : ℕ) : ℝ) < (n : ℝ) := by
    exact_mod_cast hBig
  have hSubReal : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hSelfLe : (prefixSelfConst : ℝ) ≤ (cMax : ℝ) := by
    exact_mod_cast le_max_left prefixSelfConst _
  have hXorLe :
      ((xorAdaptationSim.simConst + prefixComplexity [] + prefixDropCondConst : ℕ) : ℝ) ≤
      (cMax : ℝ) := by
    exact_mod_cast le_max_right prefixSelfConst _
  refine ⟨n, S₀, D, σ, hGe3, hS₀, hD, hσ, hSim, hMS₀, ?_, ?_⟩
  · rw [hLog] at hMD ⊢
    rw [hSubReal] at hCond
    push_cast at hBigReal
    linarith
  · rw [hLog] at hMD ⊢
    rw [hSubReal] at hSelf
    push_cast at hBigReal
    linarith

/-- Sharp repaired statement of Lemma 2: under conditional
uninformativeness $K_U(\sigma \mid \mathcal{D}) \le K_U(\sigma \mid \langle S_0, \mathcal{D}
\rangle) + c_0$, any `ReversibleAdaptationSim` satisfies
$\Herase \ge \MutInfo(S : \sigma(\Class)) - \MutInfo(\mathcal{D} : \sigma(\Class)) -
(c_U(\tilde{\mathcal{A}}) + c_0)$. -/
theorem lemma2_repaired {α : Type*} (C : TaskClass α)
    (sim : ReversibleAdaptationSim) {S₀ D adv S : List Bool} {c₀ : ℕ} {Herase : ℝ}
    (hS : sim.simFn S₀ D adv = S)
    (hCondUninf : prefixComplexityCond C.descriptor D ≤
      prefixComplexityCond C.descriptor (pairStrings S₀ D) + c₀)
    (hAdv : (prefixComplexityCond adv (pairStrings S₀ D) : ℝ) ≤ Herase) :
    prefixMutualInfoReal S C.descriptor - prefixMutualInfoReal D C.descriptor -
      ((sim.univConst + c₀ : ℕ) : ℝ) ≤ Herase :=
  erasure_ge_of_reversibleSim C sim hS hCondUninf hAdv

end Lemma2Erratum

end Papers.arxiv_2604_20897

end
