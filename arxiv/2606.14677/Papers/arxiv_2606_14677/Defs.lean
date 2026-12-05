module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathys Rennela, "Quasilinear Equivalence Checking for Detector Error Models", arXiv:2606.14677 (v1),
https://arxiv.org/abs/2606.14677. Original paper copyright (c) 2026 Mathys Rennela, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Detector Error Model Terms, Scope Distributions, and Decoder-Equivalence

Formalization of Section 2 (and Remark `rem:prob` and Lemma `lem:xorfold` of Section 3) of
Mathys Rennela, *Quasilinear Equivalence Checking for Detector Error Models* (`arXiv:2606.14677v1`).

## Main declarations

- **XOR-fold and probability domain $[0, 0.5)$**:
  - `Papers.arxiv_2606_14677.xorFoldReal`, `Papers.arxiv_2606_14677.xorFoldReal_def`,
    `Papers.arxiv_2606_14677.xorFoldReal_comm`, `Papers.arxiv_2606_14677.xorFoldReal_assoc`,
    `Papers.arxiv_2606_14677.xorFoldReal_zero`, `Papers.arxiv_2606_14677.zero_xorFoldReal`,
    `Papers.arxiv_2606_14677.one_sub_two_mul_xorFoldReal`,
    `Papers.arxiv_2606_14677.xorFoldReal_mem_halfOpen`,
    `Papers.arxiv_2606_14677.xorFoldReal_half_absorbs`.
  - `Papers.arxiv_2606_14677.Prob`, `Papers.arxiv_2606_14677.Prob.ofRat`,
    `Papers.arxiv_2606_14677.Prob.coe_ofRat`, `Papers.arxiv_2606_14677.Prob.xorFold`,
    `Papers.arxiv_2606_14677.Prob.coe_xorFold`, `Papers.arxiv_2606_14677.Prob.xorFold_comm`,
    `Papers.arxiv_2606_14677.Prob.xorFold_assoc`, `Papers.arxiv_2606_14677.Prob.zero_xorFold`,
    `Papers.arxiv_2606_14677.Prob.xorFold_zero`,
    `Papers.arxiv_2606_14677.Prob.xorFold_eq_zero_iff`,
    `Papers.arxiv_2606_14677.Prob.one_sub_two_mul_pos`, `Papers.arxiv_2606_14677.Prob.le_one`,
    `Papers.arxiv_2606_14677.Prob.toUnitInterval`.
- **DEM term grammar & structural metrics**:
  - `Papers.arxiv_2606_14677.DemTerm`, `Papers.arxiv_2606_14677.DemTerm.repeatDepth`,
    `Papers.arxiv_2606_14677.DemTerm.IsFlat`, `Papers.arxiv_2606_14677.DemTerm.isFlat_iff`,
    `Papers.arxiv_2606_14677.DemTerm.instrCount`,
    `Papers.arxiv_2606_14677.DemTerm.nodeCount`,
    `Papers.arxiv_2606_14677.DemTerm.nodeCount_pos`,
    `Papers.arxiv_2606_14677.DemTerm.targetCount`,
    `Papers.arxiv_2606_14677.DemTerm.targetSet`.
- **Configuration space, effective targets, XOR-convolution & scope distributions**:
  - `Papers.arxiv_2606_14677.DemConfig`, `Papers.arxiv_2606_14677.demConfig_add_self`,
    `Papers.arxiv_2606_14677.demConfig_neg`, `Papers.arxiv_2606_14677.demConfig_sub_eq_add`.
  - `Papers.arxiv_2606_14677.effectiveTargets`,
    `Papers.arxiv_2606_14677.mem_effectiveTargets_iff`,
    `Papers.arxiv_2606_14677.effectiveTargets_empty`,
    `Papers.arxiv_2606_14677.effectiveTargets_add_pair`,
    `Papers.arxiv_2606_14677.effectiveTargets_nodup`,
    `Papers.arxiv_2606_14677.effectiveTargets_subset_toFinset`.
  - `Papers.arxiv_2606_14677.targetVec`, `Papers.arxiv_2606_14677.targetVec_empty`,
    `Papers.arxiv_2606_14677.targetVec_add_pair`,
    `Papers.arxiv_2606_14677.targetVec_eq_zero_iff`,
    `Papers.arxiv_2606_14677.targetVec_inj_on_nodup`.
  - `Papers.arxiv_2606_14677.xorConv`, `Papers.arxiv_2606_14677.xorConv_apply`,
    `Papers.arxiv_2606_14677.xorConv_demConfig_apply`, `Papers.arxiv_2606_14677.xorConv_comm`,
    `Papers.arxiv_2606_14677.xorConv_assoc`, `Papers.arxiv_2606_14677.pure_zero_xorConv`,
    `Papers.arxiv_2606_14677.xorConv_pure_zero`, `Papers.arxiv_2606_14677.xorConvPow`.
  - `Papers.arxiv_2606_14677.bernoulliBoolPMF`,
    `Papers.arxiv_2606_14677.bernoulliConfigPMF`,
    `Papers.arxiv_2606_14677.bernoulliConfigPMF_zero_prob`,
    `Papers.arxiv_2606_14677.bernoulliConfigPMF_zero_vec`,
    `Papers.arxiv_2606_14677.bernoulliConfigPMF_apply_zero`,
    `Papers.arxiv_2606_14677.bernoulliConfigPMF_apply_self`,
    `Papers.arxiv_2606_14677.bernoulliConfigPMF_apply_of_ne`,
    `Papers.arxiv_2606_14677.xorConv_bernoulliConfigPMF_same`.
  - `Papers.arxiv_2606_14677.scopeDist`.
- **Giry monad `Measure` bridge**:
  - `Papers.arxiv_2606_14677.xorConvMeasure`, `Papers.arxiv_2606_14677.scopeDistMeasure`,
    `Papers.arxiv_2606_14677.toMeasure_bernoulliConfigPMF`,
    `Papers.arxiv_2606_14677.toMeasure_xorConv`,
    `Papers.arxiv_2606_14677.toMeasure_scopeDist`,
    `Papers.arxiv_2606_14677.scopeDistMeasure_eq_iff`.
- **Unrolling & decoder-equivalence**:
  - `Papers.arxiv_2606_14677.repeatSeqPos`, `Papers.arxiv_2606_14677.repeatSeqPos_one`,
    `Papers.arxiv_2606_14677.repeatSeqPos_succ`,
    `Papers.arxiv_2606_14677.scopeDist_repeatSeqPos`.
  - `Papers.arxiv_2606_14677.DemTerm.unroll`, `Papers.arxiv_2606_14677.isFlat_unroll`,
    `Papers.arxiv_2606_14677.scopeDist_unroll_repeat`.
  - `Papers.arxiv_2606_14677.DecoderEquiv`, `Papers.arxiv_2606_14677.decoderEquiv_def`,
    `Papers.arxiv_2606_14677.decoderEquiv_iff`, `Papers.arxiv_2606_14677.decoderEquiv_refl`,
    `Papers.arxiv_2606_14677.decoderEquiv_symm`, `Papers.arxiv_2606_14677.decoderEquiv_trans`,
    `Papers.arxiv_2606_14677.decoderEquiv_congr_seq`.
- **Worked example**:
  - `Papers.arxiv_2606_14677.exampleTermOne`,
    `Papers.arxiv_2606_14677.exampleTermOne_cancel_prob`.

## Source correspondence

`arXiv:2606.14677v1`:

- Section 2: `DemTerm`, `DemTerm.repeatDepth`, `DemTerm.IsFlat`,
  `DemTerm.instrCount`, `DemTerm.nodeCount`, `DemTerm.targetCount`, `DemTerm.targetSet`.
- Section 2 (Example 1): `exampleTermOne`, `exampleTermOne_cancel_prob`.
- Section 2: `DemTerm.repeatDepth`, `DemTerm.IsFlat`.
- Section 2: `xorFoldReal`, `DemConfig`, `effectiveTargets`,
  `targetVec`, `xorConv`, `bernoulliBoolPMF`, `bernoulliConfigPMF`, `scopeDist`,
  `xorConvMeasure`, `scopeDistMeasure`, `toMeasure_scopeDist`.
- Section 2: `repeatSeqPos`, `DemTerm.unroll`, `isFlat_unroll`.
- Section 2: `DecoderEquiv`.
- Section 3: `Prob`, `Prob.xorFold`,
  `Prob.xorFold_comm`, `Prob.xorFold_assoc`, `Prob.zero_xorFold`, `Prob.xorFold_zero`,
  `xorFoldReal_mem_halfOpen`, `xorFoldReal_half_absorbs`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal

namespace Papers.arxiv_2606_14677

/-! ### 1. XOR-Fold Operation and Probability Domain $[0, 0.5)$ -/

section XorFoldAndProb

/-- Real-valued XOR-fold operation $p \oplus q = p + q - 2pq$ combining two independent
Boolean fault probabilities. -/
def xorFoldReal (p q : ℝ) : ℝ :=
  p + q - 2 * p * q

/-- Definitional unfolding lemma for `xorFoldReal`. -/
theorem xorFoldReal_def (p q : ℝ) : xorFoldReal p q = p + q - 2 * p * q :=
  rfl

/-- Commutativity of real XOR-fold. -/
theorem xorFoldReal_comm (p q : ℝ) : xorFoldReal p q = xorFoldReal q p := by
  simp only [xorFoldReal_def]
  ring

/-- Associativity of real XOR-fold. -/
theorem xorFoldReal_assoc (p q r : ℝ) :
    xorFoldReal (xorFoldReal p q) r = xorFoldReal p (xorFoldReal q r) := by
  simp only [xorFoldReal_def]
  ring

/-- Right identity of $0$ for real XOR-fold. -/
@[simp]
theorem xorFoldReal_zero (p : ℝ) : xorFoldReal p 0 = p := by
  simp [xorFoldReal_def]

/-- Left identity of $0$ for real XOR-fold. -/
@[simp]
theorem zero_xorFoldReal (p : ℝ) : xorFoldReal 0 p = p := by
  simp [xorFoldReal_def]

/-- Multiplicativity of the character factor $f(p) = 1 - 2p$ under `xorFoldReal`. -/
theorem one_sub_two_mul_xorFoldReal (p q : ℝ) :
    1 - 2 * xorFoldReal p q = (1 - 2 * p) * (1 - 2 * q) := by
  simp only [xorFoldReal_def]
  ring

/-- Closure of $[0, 1/2)$ under `xorFoldReal`. -/
theorem xorFoldReal_mem_halfOpen {p q : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p < 1 / 2) (hq0 : 0 ≤ q) (hq1 : q < 1 / 2) :
    0 ≤ xorFoldReal p q ∧ xorFoldReal p q < 1 / 2 := by
  rw [xorFoldReal_def]
  refine ⟨?_, ?_⟩
  · nlinarith
  · have hmul : (1 - 2 * p) * (1 - 2 * q) > 0 := mul_pos (by linarith) (by linarith)
    linarith

/-- Absorption of the uniform boundary $p = 1/2$ under `xorFoldReal`. -/
theorem xorFoldReal_half_absorbs (p : ℝ) : xorFoldReal p (1 / 2) = 1 / 2 := by
  simp only [xorFoldReal_def]
  ring

/-- Valid fault probability $p \in [0, 1/2)$ for detector error model instructions. -/
@[ext]
structure Prob where
  /-- Underlying real probability value. -/
  val : ℝ
  /-- Nonnegativity $0 \le p$. -/
  nonneg : 0 ≤ val
  /-- Strict upper bound $p < 1/2$. -/
  lt_half : val < 1 / 2

instance : CoeOut Prob ℝ where
  coe p := p.val

@[simp]
theorem Prob.coe_mk (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1 / 2) :
    ((⟨x, h0, h1⟩ : Prob) : ℝ) = x :=
  rfl

/-- Coercion from `Prob` to `ℝ` is injective. -/
theorem Prob.coe_injective : Function.Injective (fun p : Prob ↦ (p : ℝ)) :=
  fun _ _ h ↦ Prob.ext h

@[simp]
theorem Prob.coe_inj {p q : Prob} : (p : ℝ) = q ↔ p = q :=
  Prob.coe_injective.eq_iff

instance : Zero Prob where
  zero := ⟨0, le_rfl, by norm_num⟩

@[simp]
theorem Prob.coe_zero : ((0 : Prob) : ℝ) = 0 :=
  rfl

noncomputable instance : DecidableEq Prob :=
  fun p q ↦ decidable_of_iff ((p : ℝ) = q) Prob.coe_inj

/-- Constructs a `Prob` from a rational number $q \in [0, 1/2)$. -/
def Prob.ofRat (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1 / 2) : Prob where
  val := (q : ℝ)
  nonneg := Rat.cast_nonneg.mpr hq0
  lt_half := by
    have h : ((q : ℚ) : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hq1
    simpa using h

@[simp]
theorem Prob.coe_ofRat (q : ℚ) (hq0 : 0 ≤ q) (hq1 : q < 1 / 2) :
    ((Prob.ofRat q hq0 hq1 : Prob) : ℝ) = q :=
  rfl

/-- XOR-fold operation $p \oplus q$ on `Prob`. -/
def Prob.xorFold (p q : Prob) : Prob where
  val := xorFoldReal p q
  nonneg := (xorFoldReal_mem_halfOpen p.nonneg p.lt_half q.nonneg q.lt_half).1
  lt_half := (xorFoldReal_mem_halfOpen p.nonneg p.lt_half q.nonneg q.lt_half).2

@[simp]
theorem Prob.coe_xorFold (p q : Prob) : ((p.xorFold q : Prob) : ℝ) = xorFoldReal p q :=
  rfl

/-- Commutativity of XOR-fold on `Prob`. -/
theorem Prob.xorFold_comm (p q : Prob) : p.xorFold q = q.xorFold p := by
  ext
  exact xorFoldReal_comm p q

/-- Associativity of XOR-fold on `Prob`. -/
theorem Prob.xorFold_assoc (p q r : Prob) :
    (p.xorFold q).xorFold r = p.xorFold (q.xorFold r) := by
  ext
  exact xorFoldReal_assoc p q r

@[simp]
theorem Prob.zero_xorFold (p : Prob) : (0 : Prob).xorFold p = p := by
  ext
  simp

@[simp]
theorem Prob.xorFold_zero (p : Prob) : p.xorFold 0 = p := by
  ext
  simp

/-- Two fault probabilities in $[0, 1/2)$ XOR-fold to $0$ if and only if both are $0$. -/
theorem Prob.xorFold_eq_zero_iff (p q : Prob) : p.xorFold q = 0 ↔ p = 0 ∧ q = 0 := by
  constructor
  · intro h
    have hreal : (p : ℝ) + q - 2 * p * q = 0 := by
      simpa [← Prob.coe_inj, xorFoldReal_def] using h
    have hq_nonneg : 0 ≤ (q : ℝ) := q.nonneg
    have hp_nonneg : 0 ≤ (p : ℝ) := p.nonneg
    have hq_factor : 0 < 1 - 2 * (q : ℝ) := by linarith [q.lt_half]
    have hprod_nonneg : 0 ≤ (p : ℝ) * (1 - 2 * q) := mul_nonneg hp_nonneg hq_factor.le
    have hsum : (p : ℝ) * (1 - 2 * q) + q = 0 := by linarith
    have hq0 : (q : ℝ) = 0 := by linarith
    have hprod0 : (p : ℝ) * (1 - 2 * q) = 0 := by linarith
    have hp0 : (p : ℝ) = 0 := (mul_eq_zero.mp hprod0).resolve_right hq_factor.ne'
    exact ⟨Prob.coe_injective hp0, Prob.coe_injective hq0⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- Positivity of $1 - 2p$ for $p \in [0, 1/2)$. -/
theorem Prob.one_sub_two_mul_pos (p : Prob) : 0 < 1 - 2 * (p : ℝ) := by
  linarith [p.lt_half]

/-- Upper bound $p \le 1$ for $p \in [0, 1/2)$. -/
theorem Prob.le_one (p : Prob) : (p : ℝ) ≤ 1 := by
  linarith [p.lt_half]

/-- Embedding of `Prob` into the standard unit interval $[0, 1]$. -/
def Prob.toUnitInterval (p : Prob) : unitInterval :=
  ⟨p, p.nonneg, p.le_one⟩

@[simp]
theorem Prob.coe_toUnitInterval (p : Prob) : ((p.toUnitInterval : unitInterval) : ℝ) = p :=
  rfl

end XorFoldAndProb

/-! ### 2. Detector Error Model Term Grammar and Structural Metrics -/

section DemGrammar

/-- Abstract syntax of a detector error model (DEM) term over detector indices `D` and
observable indices `O` (error-mechanism fragment with resolved detector coordinates). -/
inductive DemTerm (D O : Type*) where
  /-- Empty term $\varepsilon$. -/
  | empty : DemTerm D O
  /-- Fault instruction $\mathtt{error}(p)\,S$ with probability $p \in [0, 1/2)$ and
  target multiset $S$. -/
  | error (prob : Prob) (targets : Multiset (D ⊕ O)) : DemTerm D O
  /-- Sequential composition $t_1 \,;\, t_2$. -/
  | seq (fst snd : DemTerm D O) : DemTerm D O
  /-- Repeat block $\mathtt{REPEAT}\;N\;\{t\}$ with repetition count $N \in \mathbb{N}_{\ge 1}$. -/
  | repeat (count : ℕ+) (body : DemTerm D O) : DemTerm D O

variable {D O : Type*}

/-- Maximum nesting depth $d(t)$ of `REPEAT` blocks in a DEM term $t$. -/
def DemTerm.repeatDepth : DemTerm D O → ℕ
  | .empty => 0
  | .error _ _ => 0
  | .seq t₁ t₂ => max t₁.repeatDepth t₂.repeatDepth
  | .repeat _ body => body.repeatDepth + 1

@[simp]
theorem DemTerm.repeatDepth_empty : (DemTerm.empty : DemTerm D O).repeatDepth = 0 :=
  rfl

@[simp]
theorem DemTerm.repeatDepth_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).repeatDepth = 0 :=
  rfl

@[simp]
theorem DemTerm.repeatDepth_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).repeatDepth = max t₁.repeatDepth t₂.repeatDepth :=
  rfl

@[simp]
theorem DemTerm.repeatDepth_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).repeatDepth = body.repeatDepth + 1 :=
  rfl

/-- A DEM term is flat if it contains no `REPEAT` blocks ($d(t) = 0$). -/
def DemTerm.IsFlat (t : DemTerm D O) : Prop :=
  t.repeatDepth = 0

/-- Definitional unfolding lemma for `DemTerm.IsFlat`. -/
theorem DemTerm.isFlat_def (t : DemTerm D O) : t.IsFlat = (t.repeatDepth = 0) :=
  rfl

/-- Characterization of `DemTerm.IsFlat` as `repeatDepth = 0`. -/
theorem DemTerm.isFlat_iff {t : DemTerm D O} : t.IsFlat ↔ t.repeatDepth = 0 :=
  Iff.rfl

@[simp]
theorem DemTerm.isFlat_empty : (DemTerm.empty : DemTerm D O).IsFlat := by
  simp [DemTerm.isFlat_def]

@[simp]
theorem DemTerm.isFlat_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).IsFlat := by
  simp [DemTerm.isFlat_def]

@[simp]
theorem DemTerm.isFlat_seq {t₁ t₂ : DemTerm D O} :
    (DemTerm.seq t₁ t₂).IsFlat ↔ t₁.IsFlat ∧ t₂.IsFlat := by
  simp [DemTerm.isFlat_def]

@[simp]
theorem DemTerm.not_isFlat_repeat (n : ℕ+) (body : DemTerm D O) :
    ¬ (DemTerm.repeat n body).IsFlat := by
  simp [DemTerm.isFlat_def]

/-- Total number of `error` instructions appearing across all scopes of a DEM term. -/
def DemTerm.instrCount : DemTerm D O → ℕ
  | .empty => 0
  | .error _ _ => 1
  | .seq t₁ t₂ => t₁.instrCount + t₂.instrCount
  | .repeat _ body => body.instrCount

@[simp]
theorem DemTerm.instrCount_empty : (DemTerm.empty : DemTerm D O).instrCount = 0 :=
  rfl

@[simp]
theorem DemTerm.instrCount_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).instrCount = 1 :=
  rfl

@[simp]
theorem DemTerm.instrCount_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).instrCount = t₁.instrCount + t₂.instrCount :=
  rfl

@[simp]
theorem DemTerm.instrCount_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).instrCount = body.instrCount :=
  rfl

/-- AST node weight $C(t)$ of a DEM term, used for termination of rewriting. -/
def DemTerm.nodeCount : DemTerm D O → ℕ
  | .empty => 1
  | .error _ _ => 2
  | .seq t₁ t₂ => t₁.nodeCount + t₂.nodeCount + 1
  | .repeat _ body => 1 + body.nodeCount

@[simp]
theorem DemTerm.nodeCount_empty : (DemTerm.empty : DemTerm D O).nodeCount = 1 :=
  rfl

@[simp]
theorem DemTerm.nodeCount_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).nodeCount = 2 :=
  rfl

@[simp]
theorem DemTerm.nodeCount_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).nodeCount = t₁.nodeCount + t₂.nodeCount + 1 :=
  rfl

@[simp]
theorem DemTerm.nodeCount_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).nodeCount = 1 + body.nodeCount :=
  rfl

/-- Every DEM term has strictly positive AST node weight $C(t) > 0$. -/
theorem DemTerm.nodeCount_pos (t : DemTerm D O) : 0 < t.nodeCount := by
  induction t <;> simp

/-- Total target multiplicity $T(t)$ summed across all `error` instructions in $t$. -/
def DemTerm.targetCount : DemTerm D O → ℕ
  | .empty => 0
  | .error _ S => Multiset.card S
  | .seq t₁ t₂ => t₁.targetCount + t₂.targetCount
  | .repeat _ body => body.targetCount

@[simp]
theorem DemTerm.targetCount_empty : (DemTerm.empty : DemTerm D O).targetCount = 0 :=
  rfl

@[simp]
theorem DemTerm.targetCount_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).targetCount = Multiset.card S :=
  rfl

@[simp]
theorem DemTerm.targetCount_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).targetCount = t₁.targetCount + t₂.targetCount :=
  rfl

@[simp]
theorem DemTerm.targetCount_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).targetCount = body.targetCount :=
  rfl

/-- Finset of all detector and observable targets appearing across all instructions of $t$. -/
def DemTerm.targetSet [DecidableEq D] [DecidableEq O] : DemTerm D O → Finset (D ⊕ O)
  | .empty => ∅
  | .error _ S => S.toFinset
  | .seq t₁ t₂ => t₁.targetSet ∪ t₂.targetSet
  | .repeat _ body => body.targetSet

@[simp]
theorem DemTerm.targetSet_empty [DecidableEq D] [DecidableEq O] :
    (DemTerm.empty : DemTerm D O).targetSet = ∅ :=
  rfl

@[simp]
theorem DemTerm.targetSet_error [DecidableEq D] [DecidableEq O]
    (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).targetSet = S.toFinset :=
  rfl

@[simp]
theorem DemTerm.targetSet_seq [DecidableEq D] [DecidableEq O] (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).targetSet = t₁.targetSet ∪ t₂.targetSet :=
  rfl

@[simp]
theorem DemTerm.targetSet_repeat [DecidableEq D] [DecidableEq O]
    (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).targetSet = body.targetSet :=
  rfl

end DemGrammar

/-! ### 3. Configuration Space, Effective Targets, XOR-Convolution, and Scope Distribution -/

section ScopeDist

/-- Boolean outcome space $\{0,1\}^{\mathbb{D}} \times \{0,1\}^{\mathbb{O}}$ of detector
syndromes and logical observable flips under bitwise addition modulo 2. -/
abbrev DemConfig (D O : Type*) :=
  (D → ZMod 2) × (O → ZMod 2)

@[simp]
theorem demConfig_add_self {D O : Type*} (x : DemConfig D O) : x + x = 0 := by
  have h : ∀ a : ZMod 2, a + a = 0 := by decide
  ext d <;> exact h _

@[simp]
theorem demConfig_neg {D O : Type*} (x : DemConfig D O) : -x = x := by
  rw [neg_eq_iff_add_eq_zero, demConfig_add_self]

@[simp]
theorem demConfig_sub_eq_add {D O : Type*} (x y : DemConfig D O) : x - y = x + y := by
  rw [sub_eq_add_neg, demConfig_neg]

section Targets

variable {D O : Type*} [DecidableEq D] [DecidableEq O]

/-- Effective target set $\widehat{S}$ of a target multiset $S$, retaining targets that appear
an odd number of times in $S$. -/
def effectiveTargets (S : Multiset (D ⊕ O)) : Finset (D ⊕ O) :=
  S.toFinset.filter (fun x ↦ Odd (S.count x))

/-- Definitional unfolding lemma for `effectiveTargets`. -/
theorem effectiveTargets_def (S : Multiset (D ⊕ O)) :
    effectiveTargets S = S.toFinset.filter (fun x ↦ Odd (S.count x)) :=
  rfl

@[simp]
theorem mem_effectiveTargets_iff {S : Multiset (D ⊕ O)} {x : D ⊕ O} :
    x ∈ effectiveTargets S ↔ Odd (S.count x) := by
  simp only [effectiveTargets_def, Finset.mem_filter, Multiset.mem_toFinset, and_iff_right_iff_imp]
  intro hx
  by_contra hnot
  rw [Multiset.count_eq_zero_of_notMem hnot] at hx
  exact (by decide : ¬ Odd 0) hx

@[simp]
theorem effectiveTargets_empty : effectiveTargets (0 : Multiset (D ⊕ O)) = ∅ := by
  ext x
  simp

@[simp]
theorem effectiveTargets_add_pair (S : Multiset (D ⊕ O)) (x : D ⊕ O) :
    effectiveTargets (x ::ₘ x ::ₘ S) = effectiveTargets S := by
  ext y
  simp only [mem_effectiveTargets_iff]
  by_cases hy : y = x
  · subst hy
    simp [Nat.odd_add]
  · simp [Multiset.count_cons_of_ne hy]

/-- The multiset underlying `effectiveTargets S` has no duplicates. -/
theorem effectiveTargets_nodup (S : Multiset (D ⊕ O)) : (effectiveTargets S).val.Nodup :=
  (effectiveTargets S).nodup

/-- Every effective target belongs to the underlying support finset `S.toFinset`. -/
theorem effectiveTargets_subset_toFinset (S : Multiset (D ⊕ O)) :
    effectiveTargets S ⊆ S.toFinset :=
  Finset.filter_subset _ _

/-- Characteristic configuration vector $(\chi_{\widehat{S} \cap \mathbb{D}},
\chi_{\widehat{S} \cap \mathbb{O}})$ of a target multiset $S$. -/
def targetVec (S : Multiset (D ⊕ O)) : DemConfig D O :=
  (fun d ↦ if Sum.inl d ∈ effectiveTargets S then 1 else 0,
   fun o ↦ if Sum.inr o ∈ effectiveTargets S then 1 else 0)

/-- Definitional unfolding lemma for `targetVec`. -/
theorem targetVec_def (S : Multiset (D ⊕ O)) :
    targetVec S =
      (fun d ↦ if Sum.inl d ∈ effectiveTargets S then 1 else 0,
       fun o ↦ if Sum.inr o ∈ effectiveTargets S then 1 else 0) :=
  rfl

@[simp]
theorem targetVec_fst (S : Multiset (D ⊕ O)) (d : D) :
    (targetVec S).1 d = if Sum.inl d ∈ effectiveTargets S then 1 else 0 :=
  rfl

@[simp]
theorem targetVec_snd (S : Multiset (D ⊕ O)) (o : O) :
    (targetVec S).2 o = if Sum.inr o ∈ effectiveTargets S then 1 else 0 :=
  rfl

@[simp]
theorem targetVec_empty : targetVec (0 : Multiset (D ⊕ O)) = 0 := by
  ext d <;> simp

@[simp]
theorem targetVec_add_pair (S : Multiset (D ⊕ O)) (x : D ⊕ O) :
    targetVec (x ::ₘ x ::ₘ S) = targetVec S := by
  simp [targetVec_def]

/-- Equality of target vectors coincides with equality of effective target sets. -/
theorem targetVec_eq_iff_effectiveTargets_eq (S₁ S₂ : Multiset (D ⊕ O)) :
    targetVec S₁ = targetVec S₂ ↔ effectiveTargets S₁ = effectiveTargets S₂ := by
  constructor
  · intro h
    ext x
    cases x with
    | inl d =>
      have hd : (targetVec S₁).1 d = (targetVec S₂).1 d := congrFun (congrArg Prod.fst h) d
      by_cases h1 : Sum.inl d ∈ effectiveTargets S₁ <;>
        by_cases h2 : Sum.inl d ∈ effectiveTargets S₂
      · exact iff_of_true h1 h2
      · simp only [targetVec_fst, h1, ↓reduceIte, h2] at hd
        exact absurd hd (by decide)
      · simp only [targetVec_fst, h1, ↓reduceIte, h2] at hd
        exact absurd hd.symm (by decide)
      · exact iff_of_false h1 h2
    | inr o =>
      have ho : (targetVec S₁).2 o = (targetVec S₂).2 o := congrFun (congrArg Prod.snd h) o
      by_cases h1 : Sum.inr o ∈ effectiveTargets S₁ <;>
        by_cases h2 : Sum.inr o ∈ effectiveTargets S₂
      · exact iff_of_true h1 h2
      · simp only [targetVec_snd, h1, ↓reduceIte, h2] at ho
        exact absurd ho (by decide)
      · simp only [targetVec_snd, h1, ↓reduceIte, h2] at ho
        exact absurd ho.symm (by decide)
      · exact iff_of_false h1 h2
  · intro h
    simp [targetVec_def, h]

/-- A target multiset has zero characteristic vector if and only if its effective target set is
empty. -/
theorem targetVec_eq_zero_iff (S : Multiset (D ⊕ O)) :
    targetVec S = 0 ↔ effectiveTargets S = ∅ := by
  rw [← targetVec_empty (D := D) (O := O), targetVec_eq_iff_effectiveTargets_eq,
    effectiveTargets_empty]

/-- On duplicate-free target multisets, `targetVec` is injective. -/
theorem targetVec_inj_on_nodup :
    Set.InjOn (targetVec (D := D) (O := O)) {S : Multiset (D ⊕ O) | S.Nodup} := by
  intro S₁ h₁ S₂ h₂ heq
  have heff : effectiveTargets S₁ = effectiveTargets S₂ :=
    (targetVec_eq_iff_effectiveTargets_eq S₁ S₂).mp heq
  refine (Multiset.Nodup.ext h₁ h₂).mpr fun x ↦ ?_
  have hx : x ∈ effectiveTargets S₁ ↔ x ∈ effectiveTargets S₂ := by rw [heff]
  simp only [mem_effectiveTargets_iff] at hx
  by_cases hm₁ : x ∈ S₁ <;> by_cases hm₂ : x ∈ S₂
  · exact iff_of_true hm₁ hm₂
  · rw [Multiset.count_eq_one_of_mem h₁ hm₁, Multiset.count_eq_zero_of_notMem hm₂] at hx
    exact absurd (hx.mp odd_one) (by decide)
  · rw [Multiset.count_eq_zero_of_notMem hm₁, Multiset.count_eq_one_of_mem h₂ hm₂] at hx
    exact absurd (hx.mpr odd_one) (by decide)
  · exact iff_of_false hm₁ hm₂

end Targets

section Convolution

variable {α : Type*} [AddCommGroup α]

/-- Pointwise XOR-convolution (pushforward of independent sum) of two `PMF`s on an additive
commutative group. -/
noncomputable def xorConv (μ ν : PMF α) : PMF α :=
  μ.bind fun x ↦ ν.map fun y ↦ x + y

/-- Definitional unfolding lemma for `xorConv`. -/
theorem xorConv_def (μ ν : PMF α) : xorConv μ ν = μ.bind fun x ↦ ν.map fun y ↦ x + y :=
  rfl

@[simp]
theorem xorConv_apply (μ ν : PMF α) (z : α) :
    xorConv μ ν z = ∑' x, μ x * ν (z - x) := by
  classical
  rw [xorConv_def, PMF.bind_apply]
  refine tsum_congr fun x ↦ congrArg (μ x * ·) ?_
  rw [PMF.map_apply]
  refine (tsum_congr fun y ↦ ?_).trans (tsum_ite_eq (z - x) (fun y ↦ ν y))
  by_cases h : z = x + y
  · have hy : y = z - x := eq_sub_of_add_eq' h.symm
    rw [ite_eq_left h, ite_eq_left hy]
  · have hy : y ≠ z - x := fun hy' ↦ h (by rw [hy', add_sub_cancel])
    rw [ite_eq_right h, ite_eq_right hy]

/-- Evaluation formula for XOR-convolution on `DemConfig D O`, where subtraction equals
bitwise addition modulo 2. -/
theorem xorConv_demConfig_apply {D O : Type*}
    (μ ν : PMF (DemConfig D O)) (z : DemConfig D O) :
    xorConv μ ν z = ∑' x, μ x * ν (z + x) := by
  simp

/-- Commutativity of XOR-convolution. -/
theorem xorConv_comm (μ ν : PMF α) : xorConv μ ν = xorConv ν μ := by
  ext z
  simp only [xorConv_apply]
  refine (Equiv.subLeft z).tsum_eq (fun x ↦ μ x * ν (z - x)) |>.symm.trans ?_
  refine tsum_congr fun x ↦ ?_
  simp [mul_comm, sub_sub_cancel]

/-- Associativity of XOR-convolution. -/
theorem xorConv_assoc (μ ν ρ : PMF α) :
    xorConv (xorConv μ ν) ρ = xorConv μ (xorConv ν ρ) := by
  simp only [xorConv_def, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp,
    Function.comp_def, add_assoc]

@[simp]
theorem pure_zero_xorConv (μ : PMF α) : xorConv (PMF.pure 0) μ = μ := by
  rw [xorConv_def, PMF.pure_bind]
  simp only [zero_add]
  exact PMF.map_id μ

@[simp]
theorem xorConv_pure_zero (μ : PMF α) : xorConv μ (PMF.pure 0) = μ := by
  rw [xorConv_comm, pure_zero_xorConv]

/-- Iterated $n$-fold XOR-convolution of a `PMF`. -/
noncomputable def xorConvPow (μ : PMF α) : ℕ → PMF α
  | 0 => PMF.pure 0
  | n + 1 => xorConv μ (xorConvPow μ n)

@[simp]
theorem xorConvPow_zero (μ : PMF α) : xorConvPow μ 0 = PMF.pure 0 :=
  rfl

@[simp]
theorem xorConvPow_succ (μ : PMF α) (n : ℕ) :
    xorConvPow μ (n + 1) = xorConv μ (xorConvPow μ n) :=
  rfl

/-- A 1-fold XOR-convolution power is the distribution itself. -/
theorem xorConvPow_one (μ : PMF α) : xorConvPow μ 1 = μ := by
  simp

/-- Additivity of exponents for iterated XOR-convolution. -/
theorem xorConvPow_add (μ : PMF α) (m n : ℕ) :
    xorConvPow μ (m + n) = xorConv (xorConvPow μ m) (xorConvPow μ n) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add, xorConvPow_succ, ih, xorConvPow_succ, xorConv_assoc]

end Convolution

section Bernoulli

/-- Boolean Bernoulli distribution assigning probability $p$ to `true` and $1 - p$ to `false`. -/
noncomputable def bernoulliBoolPMF (p : Prob) : PMF Bool :=
  PMF.ofFintype (fun b ↦ cond b (ENNReal.ofReal p) (ENNReal.ofReal (1 - p))) <| by
    rw [Fintype.sum_bool]
    simp only [Bool.cond_true, Bool.cond_false]
    rw [← ENNReal.ofReal_add p.nonneg (sub_nonneg.mpr p.le_one), add_sub_cancel, ENNReal.ofReal_one]

@[simp]
theorem bernoulliBoolPMF_true (p : Prob) : bernoulliBoolPMF p true = ENNReal.ofReal p :=
  rfl

@[simp]
theorem bernoulliBoolPMF_false (p : Prob) :
    bernoulliBoolPMF p false = ENNReal.ofReal (1 - p) :=
  rfl

@[simp]
theorem bernoulliBoolPMF_zero : bernoulliBoolPMF 0 = PMF.pure false := by
  ext b
  cases b <;> simp

private lemma bernoulliBoolPMF_xor (p q : Prob) :
    ((bernoulliBoolPMF p).bind fun b₁ ↦ (bernoulliBoolPMF q).map fun b₂ ↦ xor b₁ b₂) =
      bernoulliBoolPMF (p.xorFold q) := by
  have hp0 : 0 ≤ (p : ℝ) := p.nonneg
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.le_one
  have hq0 : 0 ≤ (q : ℝ) := q.nonneg
  have hq1 : 0 ≤ 1 - (q : ℝ) := sub_nonneg.mpr q.le_one
  ext b
  rw [PMF.bind_apply]
  simp only [PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  cases b
  · simp only [Bool.false_eq_true, Bool.not_false, ↓reduceIte, Bool.bne_false, Bool.bne_true,
      Bool.not_true, zero_add, add_zero, bernoulliBoolPMF_false, bernoulliBoolPMF_true,
      Prob.coe_xorFold, xorFoldReal_def]
    rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (mul_nonneg hp0 hq0) (mul_nonneg hp1 hq1)]
    congr 1
    ring
  · simp only [↓reduceIte, Bool.bne_true, Bool.not_true, Bool.not_false, Bool.true_eq_false,
      Bool.bne_false, zero_add, add_zero, bernoulliBoolPMF_false, bernoulliBoolPMF_true,
      Prob.coe_xorFold, xorFoldReal_def]
    rw [← ENNReal.ofReal_mul hp1, ← ENNReal.ofReal_mul hp0,
      ← ENNReal.ofReal_add (mul_nonneg hp0 hq1) (mul_nonneg hp1 hq0)]
    congr 1
    ring

/-- Point-mass Bernoulli distribution $(1 - p)\,\delta_0 + p\,\delta_v$ on a pointed type `α`. -/
noncomputable def bernoulliConfigPMF {α : Type*} [Zero α] (p : Prob) (v : α) : PMF α :=
  (bernoulliBoolPMF p).map fun b ↦ cond b v 0

/-- Definitional unfolding lemma for `bernoulliConfigPMF`. -/
theorem bernoulliConfigPMF_def {α : Type*} [Zero α] (p : Prob) (v : α) :
    bernoulliConfigPMF p v = (bernoulliBoolPMF p).map fun b ↦ cond b v 0 :=
  rfl

@[simp]
theorem bernoulliConfigPMF_zero_prob {α : Type*} [Zero α] (v : α) :
    bernoulliConfigPMF 0 v = PMF.pure 0 := by
  rw [bernoulliConfigPMF_def, bernoulliBoolPMF_zero, PMF.pure_map]
  rfl

@[simp]
theorem bernoulliConfigPMF_zero_vec {α : Type*} [Zero α] (p : Prob) :
    bernoulliConfigPMF p (0 : α) = PMF.pure 0 := by
  rw [bernoulliConfigPMF_def]
  have hconst : (fun b : Bool ↦ cond b (0 : α) 0) = Function.const Bool 0 := by
    ext b
    cases b <;> rfl
  rw [hconst, PMF.map_const]

/-- Pointwise evaluation formula for `bernoulliConfigPMF`. -/
theorem bernoulliConfigPMF_apply {α : Type*} [Zero α] [DecidableEq α] (p : Prob) (v x : α) :
    bernoulliConfigPMF p v x =
      (if x = 0 then ENNReal.ofReal (1 - p) else 0) +
        (if x = v then ENNReal.ofReal p else 0) := by
  rw [bernoulliConfigPMF_def, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [add_comm]

/-- Probability assigned to $0$ by `bernoulliConfigPMF p v` when $v \ne 0$. -/
theorem bernoulliConfigPMF_apply_zero {α : Type*} [Zero α]
    (p : Prob) {v : α} (hv : v ≠ 0) :
    bernoulliConfigPMF p v 0 = ENNReal.ofReal (1 - p) := by
  classical
  rw [bernoulliConfigPMF_apply]
  simp [hv.symm]

/-- Probability assigned to $v$ by `bernoulliConfigPMF p v` when $v \ne 0$. -/
theorem bernoulliConfigPMF_apply_self {α : Type*} [Zero α]
    (p : Prob) {v : α} (hv : v ≠ 0) :
    bernoulliConfigPMF p v v = ENNReal.ofReal p := by
  classical
  rw [bernoulliConfigPMF_apply]
  simp [hv]

/-- Zero mass outside $\{0, v\}$ for `bernoulliConfigPMF p v`. -/
theorem bernoulliConfigPMF_apply_of_ne {α : Type*} [Zero α]
    (p : Prob) {v x : α} (hx0 : x ≠ 0) (hxv : x ≠ v) :
    bernoulliConfigPMF p v x = 0 := by
  classical
  rw [bernoulliConfigPMF_apply]
  simp [hx0, hxv]

/-- XOR-convolution of two Bernoulli point-mass distributions with the same order-2 vector
fuses their probabilities via `Prob.xorFold` (Rule R1 semantics). -/
theorem xorConv_bernoulliConfigPMF_same {α : Type*} [AddCommGroup α]
    (p q : Prob) {v : α} (hv : v + v = 0) :
    xorConv (bernoulliConfigPMF p v) (bernoulliConfigPMF q v) =
      bernoulliConfigPMF (p.xorFold q) v := by
  rw [xorConv_def, bernoulliConfigPMF_def, bernoulliConfigPMF_def, bernoulliConfigPMF_def]
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]
  rw [← bernoulliBoolPMF_xor p q]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun b₁ ↦ congrArg (PMF.map · _) (funext fun b₂ ↦ ?_))
  cases b₁ <;> cases b₂ <;> simp [hv]

end Bernoulli

section ScopeDistDef

variable {D O : Type*} [DecidableEq D] [DecidableEq O]

/-- Scope distribution $\mu_t$ of a DEM term $t$ on $\{0,1\}^{\mathbb{D}} \times
\{0,1\}^{\mathbb{O}}$. Repeat blocks contribute $\delta_{(\mathbf{0},\mathbf{0})}$ at their
enclosing scope because their body defines a separate scope. -/
noncomputable def scopeDist : DemTerm D O → PMF (DemConfig D O)
  | .empty => PMF.pure 0
  | .error p S => bernoulliConfigPMF p (targetVec S)
  | .seq t₁ t₂ => xorConv (scopeDist t₁) (scopeDist t₂)
  | .repeat _ _ => PMF.pure 0

@[simp]
theorem scopeDist_empty :
    scopeDist (DemTerm.empty : DemTerm D O) = PMF.pure 0 :=
  rfl

@[simp]
theorem scopeDist_error (p : Prob) (S : Multiset (D ⊕ O)) :
    scopeDist (DemTerm.error p S : DemTerm D O) = bernoulliConfigPMF p (targetVec S) :=
  rfl

@[simp]
theorem scopeDist_seq (t₁ t₂ : DemTerm D O) :
    scopeDist (DemTerm.seq t₁ t₂) = xorConv (scopeDist t₁) (scopeDist t₂) :=
  rfl

@[simp]
theorem scopeDist_repeat (n : ℕ+) (body : DemTerm D O) :
    scopeDist (DemTerm.repeat n body) = PMF.pure 0 :=
  rfl

end ScopeDistDef

end ScopeDist

/-! ### 4. Giry Monad `Measure` Bridge -/

section GiryBridge

open MeasureTheory

/-- Kleisli XOR-convolution of measures in the Giry monad via `Measure.bind` and
`Measure.map`. -/
noncomputable def xorConvMeasure {α : Type*} [MeasurableSpace α] [Add α]
    (μ ν : Measure α) : Measure α :=
  μ.bind fun x ↦ ν.map fun y ↦ x + y

/-- Definitional unfolding lemma for `xorConvMeasure`. -/
theorem xorConvMeasure_def {α : Type*} [MeasurableSpace α] [Add α]
    (μ ν : Measure α) :
    xorConvMeasure μ ν = μ.bind fun x ↦ ν.map fun y ↦ x + y :=
  rfl

local instance instMeasurableAdd₂DemConfig {D O : Type*} :
    MeasurableAdd₂ (DemConfig D O) where
  measurable_add :=
    (measurable_fst.fst.add measurable_snd.fst).prodMk
      (measurable_fst.snd.add measurable_snd.snd)

/-- Measure-valued scope distribution of a DEM term $t$ built from `Measure.dirac`,
`ProbabilityTheory.bernoulliMeasure`, and `xorConvMeasure`. -/
noncomputable def scopeDistMeasure {D O : Type*} [DecidableEq D] [DecidableEq O] :
    DemTerm D O → Measure (DemConfig D O)
  | .empty => Measure.dirac 0
  | .error p S => ProbabilityTheory.bernoulliMeasure (targetVec S) 0 p.toUnitInterval
  | .seq t₁ t₂ => xorConvMeasure (scopeDistMeasure t₁) (scopeDistMeasure t₂)
  | .repeat _ _ => Measure.dirac 0

@[simp]
theorem scopeDistMeasure_empty {D O : Type*} [DecidableEq D] [DecidableEq O] :
    scopeDistMeasure (DemTerm.empty : DemTerm D O) = Measure.dirac 0 :=
  rfl

@[simp]
theorem scopeDistMeasure_error {D O : Type*} [DecidableEq D] [DecidableEq O]
    (p : Prob) (S : Multiset (D ⊕ O)) :
    scopeDistMeasure (DemTerm.error p S : DemTerm D O) =
      ProbabilityTheory.bernoulliMeasure (targetVec S) 0 p.toUnitInterval :=
  rfl

@[simp]
theorem scopeDistMeasure_seq {D O : Type*} [DecidableEq D] [DecidableEq O]
    (t₁ t₂ : DemTerm D O) :
    scopeDistMeasure (DemTerm.seq t₁ t₂) =
      xorConvMeasure (scopeDistMeasure t₁) (scopeDistMeasure t₂) :=
  rfl

@[simp]
theorem scopeDistMeasure_repeat {D O : Type*} [DecidableEq D] [DecidableEq O]
    (n : ℕ+) (body : DemTerm D O) :
    scopeDistMeasure (DemTerm.repeat n body) = Measure.dirac 0 :=
  rfl

private lemma toMeasure_bernoulliBoolPMF (p : Prob) :
    (bernoulliBoolPMF p).toMeasure =
      ProbabilityTheory.bernoulliMeasure true false p.toUnitInterval := by
  refine ProbabilityTheory.eq_bernoulliMeasure ?_ ?_ ?_ ?_
  · intro s _ h1 h2
    have hs : s = Set.univ := by
      ext b
      cases b <;> simp [h1, h2]
    subst hs
    exact measure_univ
  · intro s _ h1 h2
    have hs : s = {true} := by
      ext b
      cases b <;> simp [h1, h2]
    subst hs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bernoulliBoolPMF_true,
      ENNReal.ofReal_eq_coe_nnreal p.nonneg]
    rfl
  · intro s _ h1 h2
    have hs : s = {false} := by
      ext b
      cases b <;> simp [h1, h2]
    subst hs
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), bernoulliBoolPMF_false,
      ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.le_one)]
    rfl
  · intro s _ h1 h2
    have hs : s = ∅ := by
      ext b
      cases b <;> simp [h1, h2]
    subst hs
    exact measure_empty

/-- Bridge identifying `(bernoulliConfigPMF p v).toMeasure` with
`ProbabilityTheory.bernoulliMeasure v 0 p.toUnitInterval`. -/
theorem toMeasure_bernoulliConfigPMF {α : Type*} [MeasurableSpace α] [Zero α]
    (p : Prob) (v : α) :
    (bernoulliConfigPMF p v).toMeasure =
      ProbabilityTheory.bernoulliMeasure v 0 p.toUnitInterval := by
  have hf : Measurable (fun b : Bool ↦ cond b v 0) := Measurable.of_discrete
  rw [bernoulliConfigPMF_def, ← PMF.toMeasure_map _ (bernoulliBoolPMF p) hf,
    toMeasure_bernoulliBoolPMF,
    ProbabilityTheory.map_bernoulliMeasure' true false hf p.toUnitInterval]
  rfl

private lemma toMeasure_eq_sum_dirac {α : Type*} [MeasurableSpace α] (μ : PMF α) :
    μ.toMeasure = Measure.sum fun x : μ.support ↦ μ x • Measure.dirac x.1 := by
  ext s hs
  rw [PMF.toMeasure_apply μ hs, Measure.sum_apply _ hs]
  have hsub : Function.support (s.indicator μ) ⊆ μ.support :=
    fun x hx ↦ (PMF.mem_support_iff μ x).2 (Set.indicator_apply_ne_zero.mp hx).2
  refine (tsum_subtype_eq_of_support_subset hsub).symm.trans ?_
  refine tsum_congr fun x ↦ ?_
  rw [smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases hx : x.1 ∈ s <;> simp [hx]

private lemma lintegral_toMeasure {α : Type*} [MeasurableSpace α] (μ : PMF α)
    {g : α → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, g x ∂μ.toMeasure = ∑' x, μ x * g x := by
  rw [toMeasure_eq_sum_dirac μ, lintegral_sum_measure]
  have h1 : (∑' x : μ.support, ∫⁻ a, g a ∂(μ x • Measure.dirac x.1)) =
      ∑' x : μ.support, μ x * g x.1 :=
    tsum_congr fun x ↦ by rw [lintegral_smul_measure, lintegral_dirac' _ hg, smul_eq_mul]
  have h2 : (∑' x : μ.support, μ x * g x.1) = ∑' x, μ x * g x := by
    refine tsum_subtype_eq_of_support_subset (f := fun x ↦ μ x * g x) fun x hx ↦ ?_
    rw [Function.mem_support, mul_ne_zero_iff] at hx
    exact (PMF.mem_support_iff μ x).2 hx.1
  exact h1.trans h2

/-- Bridge identifying `(xorConv μ ν).toMeasure` with `xorConvMeasure μ.toMeasure ν.toMeasure`. -/
theorem toMeasure_xorConv {α : Type*} [MeasurableSpace α] [AddCommGroup α] [MeasurableAdd α]
    (μ ν : PMF α) :
    (xorConv μ ν).toMeasure = xorConvMeasure μ.toMeasure ν.toMeasure := by
  have hsupp : Countable ν.support := ν.support_countable.to_subtype
  have hmap_meas : Measurable (fun x : α ↦ ν.toMeasure.map (fun y ↦ x + y)) := by
    refine Measure.measurable_measure.mpr fun s hs ↦ ?_
    have hfun : (fun x : α ↦ ν.toMeasure.map (fun y ↦ x + y) s) =
        fun x ↦ ∑' y : ν.support, ν y * s.indicator (1 : α → ℝ≥0∞) (x + y.1) := by
      ext x
      rw [Measure.map_apply (measurable_const_add x) hs, toMeasure_eq_sum_dirac ν,
        Measure.sum_apply _ ((measurable_const_add x) hs)]
      refine tsum_congr fun y ↦ ?_
      rw [smul_apply, Measure.dirac_apply' _ ((measurable_const_add x) hs), smul_eq_mul]
      by_cases hy : x + y.1 ∈ s <;> simp [hy]
    rw [hfun]
    refine Measurable.tsum fun y ↦ ?_
    exact ((measurable_one.indicator hs).comp (measurable_add_const y.1)).const_mul _
  ext s hs
  have hint : Measurable (fun x : α ↦ (ν.toMeasure.map (fun y ↦ x + y)) s) :=
    (Measure.measurable_coe hs).comp hmap_meas
  rw [xorConvMeasure_def, Measure.bind_apply hs hmap_meas.aemeasurable,
    lintegral_toMeasure μ hint, xorConv_def, PMF.toMeasure_bind_apply μ _ s hs]
  refine tsum_congr fun x ↦ congrArg (μ x * ·) ?_
  rw [PMF.toMeasure_map _ ν (measurable_const_add x)]

/-- Every DEM term's `PMF` scope distribution induces its measure-valued scope distribution. -/
theorem toMeasure_scopeDist {D O : Type*} [DecidableEq D] [DecidableEq O] (t : DemTerm D O) :
    (scopeDist t).toMeasure = scopeDistMeasure t := by
  induction t with
  | empty => simp [PMF.toMeasure_pure]
  | error p S => simp [toMeasure_bernoulliConfigPMF]
  | seq t₁ t₂ ih₁ ih₂ => simp [toMeasure_xorConv, ih₁, ih₂]
  | «repeat» n body _ => simp [PMF.toMeasure_pure]

/-- On countable detector and observable alphabets, equality of measure-valued scope
distributions is equivalent to equality of `PMF` scope distributions. -/
theorem scopeDistMeasure_eq_iff {D O : Type*} [DecidableEq D] [DecidableEq O]
    [Countable D] [Countable O] (t₁ t₂ : DemTerm D O) :
    scopeDistMeasure t₁ = scopeDistMeasure t₂ ↔ scopeDist t₁ = scopeDist t₂ := by
  rw [← toMeasure_scopeDist t₁, ← toMeasure_scopeDist t₂, PMF.toMeasure_inj]

end GiryBridge

/-! ### 5. Unrolling and Decoder-Equivalence -/

section UnrollingAndDecoderEquiv

variable {D O : Type*}

/-- Sequential composition of $n \ge 1$ copies of a DEM term $t$. -/
def repeatSeqPos (n : ℕ+) (t : DemTerm D O) : DemTerm D O :=
  Nat.rec t (fun _ acc ↦ .seq t acc) n.natPred

@[simp]
theorem repeatSeqPos_one (t : DemTerm D O) : repeatSeqPos 1 t = t :=
  rfl

/-- Unfolding a repeat block of count $n + 1$ into one copy followed by $n$ copies. -/
theorem repeatSeqPos_succ (n : ℕ+) (t : DemTerm D O) :
    repeatSeqPos (n + 1) t = DemTerm.seq t (repeatSeqPos n t) := by
  have hpred : (n + 1 : ℕ+).natPred = n.natPred + 1 := by
    simp only [PNat.natPred, PNat.add_coe, PNat.one_coe]
    have hpos : 0 < (n : ℕ) := n.pos
    omega
  rw [repeatSeqPos, hpred]
  rfl

/-- Unrolling $n \ge 1$ copies of a flat term yields a flat term. -/
theorem isFlat_repeatSeqPos (n : ℕ+) {t : DemTerm D O} (ht : t.IsFlat) :
    (repeatSeqPos n t).IsFlat := by
  induction n using PNat.recOn with
  | one => simpa using ht
  | succ n ih =>
    rw [repeatSeqPos_succ, DemTerm.isFlat_seq]
    exact ⟨ht, ih⟩

/-- Scope distribution of `repeatSeqPos n t` equals the $n$-fold XOR-convolution power of
`scopeDist t`. -/
theorem scopeDist_repeatSeqPos [DecidableEq D] [DecidableEq O]
    (n : ℕ+) (t : DemTerm D O) :
    scopeDist (repeatSeqPos n t) = xorConvPow (scopeDist t) n := by
  induction n using PNat.recOn with
  | one => simp
  | succ n ih =>
    rw [repeatSeqPos_succ, scopeDist_seq, ih]
    simp

/-- Unrolling $\mathrm{unroll}(t)$ of a DEM term $t$, replacing every `REPEAT N {t'}` block
with $N$ sequential copies of $\mathrm{unroll}(t')$. -/
def DemTerm.unroll : DemTerm D O → DemTerm D O
  | .empty => .empty
  | .error p S => .error p S
  | .seq t₁ t₂ => .seq t₁.unroll t₂.unroll
  | .repeat n body => repeatSeqPos n body.unroll

@[simp]
theorem DemTerm.unroll_empty : (DemTerm.empty : DemTerm D O).unroll = .empty :=
  rfl

@[simp]
theorem DemTerm.unroll_error (p : Prob) (S : Multiset (D ⊕ O)) :
    (DemTerm.error p S : DemTerm D O).unroll = .error p S :=
  rfl

@[simp]
theorem DemTerm.unroll_seq (t₁ t₂ : DemTerm D O) :
    (DemTerm.seq t₁ t₂).unroll = .seq t₁.unroll t₂.unroll :=
  rfl

@[simp]
theorem DemTerm.unroll_repeat (n : ℕ+) (body : DemTerm D O) :
    (DemTerm.repeat n body).unroll = repeatSeqPos n body.unroll :=
  rfl

/-- Unrolling any DEM term produces a flat term. -/
theorem isFlat_unroll (t : DemTerm D O) : t.unroll.IsFlat := by
  induction t with
  | empty => simp
  | error _ _ => simp
  | seq _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | «repeat» n _ ih => simp [isFlat_repeatSeqPos, ih]

/-- Scope distribution of an unrolled repeat block is the $n$-fold XOR-convolution power of
its unrolled body distribution. -/
theorem scopeDist_unroll_repeat [DecidableEq D] [DecidableEq O]
    (n : ℕ+) (body : DemTerm D O) :
    scopeDist (DemTerm.repeat n body).unroll = xorConvPow (scopeDist body.unroll) n := by
  rw [DemTerm.unroll_repeat, scopeDist_repeatSeqPos]

/-- Semantic decoder-equivalence $t_1 \approx t_2$, defined as equality of unrolled global
scope distributions $\mu_{\mathrm{unroll}(t_1)} = \mu_{\mathrm{unroll}(t_2)}$. -/
def DecoderEquiv [DecidableEq D] [DecidableEq O] (t₁ t₂ : DemTerm D O) : Prop :=
  scopeDist t₁.unroll = scopeDist t₂.unroll

/-- Definitional unfolding lemma for `DecoderEquiv`. -/
theorem decoderEquiv_def [DecidableEq D] [DecidableEq O] (t₁ t₂ : DemTerm D O) :
    DecoderEquiv t₁ t₂ = (scopeDist t₁.unroll = scopeDist t₂.unroll) :=
  rfl

/-- Characterization of `DecoderEquiv` as equality of unrolled scope distributions. -/
theorem decoderEquiv_iff [DecidableEq D] [DecidableEq O] {t₁ t₂ : DemTerm D O} :
    DecoderEquiv t₁ t₂ ↔ scopeDist t₁.unroll = scopeDist t₂.unroll :=
  Iff.rfl

/-- Reflexivity of decoder-equivalence. -/
theorem decoderEquiv_refl [DecidableEq D] [DecidableEq O] (t : DemTerm D O) :
    DecoderEquiv t t :=
  rfl

/-- Symmetry of decoder-equivalence. -/
theorem decoderEquiv_symm [DecidableEq D] [DecidableEq O] {t₁ t₂ : DemTerm D O}
    (h : DecoderEquiv t₁ t₂) : DecoderEquiv t₂ t₁ :=
  h.symm

/-- Transitivity of decoder-equivalence. -/
theorem decoderEquiv_trans [DecidableEq D] [DecidableEq O] {t₁ t₂ t₃ : DemTerm D O}
    (h₁ : DecoderEquiv t₁ t₂) (h₂ : DecoderEquiv t₂ t₃) : DecoderEquiv t₁ t₃ :=
  h₁.trans h₂

/-- Congruence of decoder-equivalence with respect to sequential composition. -/
theorem decoderEquiv_congr_seq [DecidableEq D] [DecidableEq O]
    {t₁ t₂ s₁ s₂ : DemTerm D O} (ht : DecoderEquiv t₁ t₂) (hs : DecoderEquiv s₁ s₂) :
    DecoderEquiv (.seq t₁ s₁) (.seq t₂ s₂) := by
  rw [decoderEquiv_iff] at ht hs ⊢
  simp only [DemTerm.unroll_seq, scopeDist_seq, ht, hs]

end UnrollingAndDecoderEquiv

/-! ### 6. Worked Section 2 Example (`Example 1`) -/

section ExampleOne

/-- First worked example from Section 2:
`error(0.1) D0 D1 L1 ; error(0.2) D1 L0` over detector and observable indices `ℕ`. -/
def exampleTermOne : DemTerm ℕ ℕ :=
  .seq
    (.error (Prob.ofRat (1 / 10) (by norm_num) (by norm_num))
      {Sum.inl 0, Sum.inl 1, Sum.inr 1})
    (.error (Prob.ofRat (1 / 5) (by norm_num) (by norm_num))
      {Sum.inl 1, Sum.inr 0})

/-- In `exampleTermOne`, simultaneous firing of both faults cancels detector $D_1$ via XOR
addition modulo 2 and occurs with exact probability $1 / 50$. -/
theorem exampleTermOne_cancel_prob :
    let v : DemConfig ℕ ℕ :=
      targetVec ({Sum.inl 0, Sum.inl 1, Sum.inr 1} : Multiset (ℕ ⊕ ℕ)) +
        targetVec ({Sum.inl 1, Sum.inr 0} : Multiset (ℕ ⊕ ℕ))
    v.1 1 = 0 ∧ (scopeDist exampleTermOne v).toReal = (1 / 50 : ℝ) := by
  classical
  let S₁ : Multiset (ℕ ⊕ ℕ) := {Sum.inl 0, Sum.inl 1, Sum.inr 1}
  let S₂ : Multiset (ℕ ⊕ ℕ) := {Sum.inl 1, Sum.inr 0}
  let p₁ : Prob := Prob.ofRat (1 / 10) (by norm_num) (by norm_num)
  let p₂ : Prob := Prob.ofRat (1 / 5) (by norm_num) (by norm_num)
  let v₁ : DemConfig ℕ ℕ := targetVec S₁
  let v₂ : DemConfig ℕ ℕ := targetVec S₂
  let v : DemConfig ℕ ℕ := v₁ + v₂
  have hv1_d0 : v₁.1 0 = 1 := by decide
  have hv1_d1 : v₁.1 1 = 1 := by decide
  have hv2_d0 : v₂.1 0 = 0 := by decide
  have hv2_d1 : v₂.1 1 = 1 := by decide
  have hv_d1 : v.1 1 = 0 := by
    change v₁.1 1 + v₂.1 1 = 0
    rw [hv1_d1, hv2_d1]
    decide
  refine ⟨hv_d1, ?_⟩
  have hv1_ne_zero : v₁ ≠ 0 := fun h ↦ by
    have : v₁.1 0 = 0 := congrFun (congrArg Prod.fst h) 0
    exact absurd (hv1_d0.symm.trans this) (by decide)
  have hv2_ne_zero : v₂ ≠ 0 := fun h ↦ by
    have : v₂.1 1 = 0 := congrFun (congrArg Prod.fst h) 1
    exact absurd (hv2_d1.symm.trans this) (by decide)
  have hv_ne_zero : v ≠ 0 := fun h ↦ by
    have : v.1 0 = 0 := congrFun (congrArg Prod.fst h) 0
    have hv_d0 : v.1 0 = 1 := by
      change v₁.1 0 + v₂.1 0 = 1
      rw [hv1_d0, hv2_d0]
      decide
    exact absurd (hv_d0.symm.trans this) (by decide)
  have hv_ne_v2 : v ≠ v₂ := fun h ↦ by
    have : v.1 0 = v₂.1 0 := congrFun (congrArg Prod.fst h) 0
    have hv_d0 : v.1 0 = 1 := by
      change v₁.1 0 + v₂.1 0 = 1
      rw [hv1_d0, hv2_d0]
      decide
    rw [hv_d0, hv2_d0] at this
    exact absurd this (by decide)
  have hv_add_v1 : v + v₁ = v₂ := by
    change (v₁ + v₂) + v₁ = v₂
    rw [add_comm v₁ v₂, add_assoc, demConfig_add_self, add_zero]
  have hterm :
      (fun x : DemConfig ℕ ℕ ↦ bernoulliConfigPMF p₁ v₁ x * bernoulliConfigPMF p₂ v₂ (v + x)) =
        fun x ↦ if x = v₁ then ENNReal.ofReal (p₁ : ℝ) * ENNReal.ofReal (p₂ : ℝ) else 0 := by
    ext x
    by_cases hxv1 : x = v₁
    · subst hxv1
      rw [ite_eq_left rfl, hv_add_v1, bernoulliConfigPMF_apply_self p₁ hv1_ne_zero,
        bernoulliConfigPMF_apply_self p₂ hv2_ne_zero]
    · rw [ite_eq_right hxv1]
      by_cases hx0 : x = 0
      · subst hx0
        rw [add_zero, bernoulliConfigPMF_apply_of_ne p₂ hv_ne_zero hv_ne_v2, mul_zero]
      · rw [bernoulliConfigPMF_apply_of_ne p₁ hx0 hxv1, zero_mul]
  have hprob : scopeDist exampleTermOne v =
      ENNReal.ofReal (p₁ : ℝ) * ENNReal.ofReal (p₂ : ℝ) := by
    change xorConv (bernoulliConfigPMF p₁ v₁) (bernoulliConfigPMF p₂ v₂) v = _
    rw [xorConv_demConfig_apply, hterm, tsum_ite_eq]
  rw [hprob, ← ENNReal.ofReal_mul p₁.nonneg, ENNReal.toReal_ofReal (mul_nonneg p₁.nonneg p₂.nonneg)]
  simp only [p₁, p₂, Prob.coe_ofRat]
  norm_num

end ExampleOne

end Papers.arxiv_2606_14677

end
