module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Piotr Frydrych, "The Extremum Stack is a
Minimal Sufficient Statistic for Rate-Independent Functionals: A Kolmogorov Complexity
Characterisation", arXiv:2605.18885 (v1), https://arxiv.org/abs/2605.18885v1.
Original paper copyright (c) 2026 Piotr Frydrych, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2605_18885.Minimality

/-!
# Staircase-Stack Minimality and Section 5 Discussion / Non-Vacuity Witnesses

This module completes the formalization of `arXiv:2605.18885v1` (`\label{lem:ri}`, and
`\label{sec:discussion}`):

- **Staircase indicator family and minimality theorem**:
  formalizes the indicator family `staircaseIndicatorFunctional` on `staircaseStack` (whose weak
  pair ordering $M \ge m$ matches the paper's $(M, m) \in \mathcal{G}_L^2, M \ge m$ index set
  verbatim), computable reconstruction `staircaseStack_reconstruction` and
  `staircaseStack_reconstruction_real`, and the two-sided Kolmogorov complexity minimality
  theorem for both Kleene-code (`queryComplexityRStaircase`, `staircaseStack_minimal_sufficient`,
  `staircaseStack_minimal_sufficient_int`, `asymptoticEq_queryComplexityRStaircase_stackComplexity`)
  and Cauchy real-approximator (`queryComplexityRealRStaircase`,
  `staircaseStack_minimal_sufficient_realR`,
  `asymptoticEq_queryComplexityRealRStaircase_stackComplexity`) query classes.
- **Section 5 discussion**:
  proves that every monotone sequence has empty `extremumStack` (`extremumStack_of_monotone`),
  constructs arbitrarily long monotone runs `monotoneRunSeq` and `monotoneDescRunSeq` of order
  $n \to \infty$ whose stacks and query complexities (`queryComplexityR`, `queryComplexityRealR`,
  `queryComplexityRStaircase`, `queryComplexityRealRStaircase`) remain constant independent of
  sequence length $n$, and constructs non-degenerate intended-domain multi-loop witnesses at
  resolution $L = 3 \ge 2$ (`multiLoopWitnessSeq`, `staircaseWitnessSeq`).

## Main declarations

- `Papers.arxiv_2605_18885.staircaseIndicatorFunctionalBool`,
  `Papers.arxiv_2605_18885.staircaseIndicatorFunctionalRat`,
  `Papers.arxiv_2605_18885.staircaseIndicatorFunctional`,
  `Papers.arxiv_2605_18885.staircaseIndicatorFunctionalRat_isInClassRRatStaircase`,
  `Papers.arxiv_2605_18885.staircaseIndicatorFunctional_isInClassRStaircase`.
- `Papers.arxiv_2605_18885.filter_validGridPairsDesc_eq_of_isValidStaircase`,
  `Papers.arxiv_2605_18885.reconstructStack_staircaseIndicatorFunctionalRat`,
  `Papers.arxiv_2605_18885.staircaseStack_reconstruction`,
  `Papers.arxiv_2605_18885.staircaseStack_reconstruction_real`,
  `Papers.arxiv_2605_18885.stackComplexity_le_of_staircaseRepresentation`.
- `Papers.arxiv_2605_18885.IsRateIndependentStaircaseCode`,
  `Papers.arxiv_2605_18885.AnswersAllRStaircaseQueries`,
  `Papers.arxiv_2605_18885.staircaseQueryMachine`,
  `Papers.arxiv_2605_18885.queryComplexityRStaircase`,
  `Papers.arxiv_2605_18885.staircaseReconPrefixMachine`,
  `Papers.arxiv_2605_18885.staircaseStack_minimal_sufficient`,
  `Papers.arxiv_2605_18885.staircaseStack_minimal_sufficient_int`,
  `Papers.arxiv_2605_18885.asymptoticEq_queryComplexityRStaircase_stackComplexity`.
- `Papers.arxiv_2605_18885.IsRealClassRStaircaseCode`,
  `Papers.arxiv_2605_18885.AnswersAllRealRStaircaseQueries`,
  `Papers.arxiv_2605_18885.staircaseRealQueryMachine`,
  `Papers.arxiv_2605_18885.queryComplexityRealRStaircase`,
  `Papers.arxiv_2605_18885.staircaseReconRealPrefixMachine`,
  `Papers.arxiv_2605_18885.staircaseStack_minimal_sufficient_realR`,
  `Papers.arxiv_2605_18885.asymptoticEq_queryComplexityRealRStaircase_stackComplexity`.
- `Papers.arxiv_2605_18885.extremumStack_of_monotone`,
  `Papers.arxiv_2605_18885.monotoneRunSeq`, `Papers.arxiv_2605_18885.monotoneDescRunSeq`,
  `Papers.arxiv_2605_18885.queryComplexityR_monotoneRunSeq_eq`,
  `Papers.arxiv_2605_18885.queryComplexityRStaircase_monotoneDescRunSeq_eq`,
  `Papers.arxiv_2605_18885.multiLoopWitnessSeq`,
  `Papers.arxiv_2605_18885.exists_intendedDomain_multiLoop_witness`,
  `Papers.arxiv_2605_18885.staircaseWitnessSeq`,
  `Papers.arxiv_2605_18885.exists_intendedDomain_staircase_witness`.

## Source correspondence

- `preisach_letter_preprint.tex` (`arXiv:2605.18885v1`):
  `\label{eq:indicator}`, and Section 5 (`\label{sec:discussion}`, lines 446–564).
-/

public section

namespace Papers.arxiv_2605_18885

open scoped KolmogorovComplexity

/-! ### Part 1: Staircase Indicator Family and Reconstruction -/

section StaircaseReconstruction

/-- Boolean staircase-stack indicator functional `decide (p ∈ staircaseStack u)`. -/
@[expose]
def staircaseIndicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) : Bool :=
  decide (p ∈ staircaseStack u)

/-- Definitional characterization of `staircaseIndicatorFunctionalBool`. -/
lemma staircaseIndicatorFunctionalBool_def {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) :
    staircaseIndicatorFunctionalBool p u = decide (p ∈ staircaseStack u) := rfl

/-- `staircaseIndicatorFunctionalBool p u = true ↔ p ∈ staircaseStack u`. -/
@[simp, grind =]
lemma staircaseIndicatorFunctionalBool_eq_true_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    staircaseIndicatorFunctionalBool p u = true ↔ p ∈ staircaseStack u := by
  rw [staircaseIndicatorFunctionalBool_def, decide_eq_true_eq]

/-- `staircaseIndicatorFunctionalBool p u = false ↔ p ∉ staircaseStack u`. -/
lemma staircaseIndicatorFunctionalBool_eq_false_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    staircaseIndicatorFunctionalBool p u = false ↔ p ∉ staircaseStack u := by
  rw [staircaseIndicatorFunctionalBool_def, decide_eq_false_iff_not]

/-- Rational staircase-stack indicator functional taking value `1` if `p ∈ staircaseStack u` and
`0` otherwise. -/
@[expose]
def staircaseIndicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) : ℚ :=
  if p ∈ staircaseStack u then 1 else 0

/-- Definitional characterization of `staircaseIndicatorFunctionalRat`. -/
lemma staircaseIndicatorFunctionalRat_def {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) :
    staircaseIndicatorFunctionalRat p u = if p ∈ staircaseStack u then 1 else 0 := rfl

/-- `staircaseIndicatorFunctionalRat p u = 1 ↔ p ∈ staircaseStack u`. -/
lemma staircaseIndicatorFunctionalRat_eq_one_iff {L : ℕ} {p : GridPoint L × GridPoint L}
    {u : GridSeq L} :
    staircaseIndicatorFunctionalRat p u = 1 ↔ p ∈ staircaseStack u := by
  rw [staircaseIndicatorFunctionalRat_def]
  split_ifs with h <;> simp [h]

/-- Real-valued staircase-stack indicator functional. -/
@[expose]
noncomputable def staircaseIndicatorFunctional {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) : ℝ :=
  if p ∈ staircaseStack u then 1 else 0

/-- Definitional characterization of `staircaseIndicatorFunctional`. -/
lemma staircaseIndicatorFunctional_def {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) :
    staircaseIndicatorFunctional p u = if p ∈ staircaseStack u then 1 else 0 := rfl

/-- Casting `staircaseIndicatorFunctionalRat p u` to `ℝ` equals
`staircaseIndicatorFunctional p u`. -/
@[simp, grind =]
lemma coe_staircaseIndicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L)
    (u : GridSeq L) :
    (staircaseIndicatorFunctionalRat p u : ℝ) = staircaseIndicatorFunctional p u := by
  rw [staircaseIndicatorFunctionalRat_def, staircaseIndicatorFunctional_def]
  split_ifs <;> simp

/-- `staircaseIndicatorFunctionalBool p` is staircase rate-independent. -/
theorem isRateIndependentStaircase_staircaseIndicatorFunctionalBool {L : ℕ}
    (p : GridPoint L × GridPoint L) :
    IsRateIndependentStaircase (staircaseIndicatorFunctionalBool p) :=
  isRateIndependentStaircase_iff.mpr fun u v huv ↦ by
    rw [staircaseIndicatorFunctionalBool_def, staircaseIndicatorFunctionalBool_def, huv]

/-- `staircaseIndicatorFunctionalRat p` is staircase rate-independent. -/
theorem isRateIndependentStaircase_staircaseIndicatorFunctionalRat {L : ℕ}
    (p : GridPoint L × GridPoint L) :
    IsRateIndependentStaircase (staircaseIndicatorFunctionalRat p) :=
  isRateIndependentStaircase_iff.mpr fun u v huv ↦ by
    rw [staircaseIndicatorFunctionalRat_def, staircaseIndicatorFunctionalRat_def, huv]

/-- `staircaseIndicatorFunctional p` is staircase rate-independent. -/
theorem isRateIndependentStaircase_staircaseIndicatorFunctional {L : ℕ}
    (p : GridPoint L × GridPoint L) :
    IsRateIndependentStaircase (staircaseIndicatorFunctional p) :=
  isRateIndependentStaircase_iff.mpr fun u v huv ↦ by
    rw [staircaseIndicatorFunctional_def, staircaseIndicatorFunctional_def, huv]

/-- `staircaseIndicatorFunctionalBool p` is primitive recursive. -/
theorem primrec_staircaseIndicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L) :
    Primrec (staircaseIndicatorFunctionalBool p) := by
  have hmem : PrimrecPred (fun u : GridSeq L ↦ p ∈ staircaseStack u) :=
    (((Primrec.eq.comp Primrec.id (Primrec.const p)).exists_mem_list).comp
      (primrec_staircaseStack L)).of_eq fun _ ↦ by simp
  exact hmem.decide.of_eq fun _ ↦ rfl

/-- `staircaseIndicatorFunctionalBool p` is computable. -/
theorem computable_staircaseIndicatorFunctionalBool {L : ℕ} (p : GridPoint L × GridPoint L) :
    Computable (staircaseIndicatorFunctionalBool p) :=
  (primrec_staircaseIndicatorFunctionalBool p).to_comp

/-- `staircaseIndicatorFunctionalRat p` is primitive recursive. -/
theorem primrec_staircaseIndicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) :
    Primrec (staircaseIndicatorFunctionalRat p) := by
  refine (Primrec.cond (primrec_staircaseIndicatorFunctionalBool p)
    (Primrec.const (1 : ℚ)) (Primrec.const (0 : ℚ))).of_eq fun u ↦ ?_
  rw [staircaseIndicatorFunctionalRat_def, staircaseIndicatorFunctionalBool_def]
  by_cases h : p ∈ staircaseStack u <;> simp [h]

/-- `staircaseIndicatorFunctionalRat p` is computable. -/
theorem computable_staircaseIndicatorFunctionalRat {L : ℕ} (p : GridPoint L × GridPoint L) :
    Computable (staircaseIndicatorFunctionalRat p) :=
  (primrec_staircaseIndicatorFunctionalRat p).to_comp

/-- Every rational staircase indicator belongs to $\mathcal{R}_{\mathbb{Q}}^{\mathrm{st}}$. -/
theorem staircaseIndicatorFunctionalRat_isInClassRRatStaircase {L : ℕ}
    (p : GridPoint L × GridPoint L) :
    IsInClassRRatStaircase L (staircaseIndicatorFunctionalRat p) :=
  (isInClassRRatStaircase_iff L).mpr
    ⟨isRateIndependentStaircase_staircaseIndicatorFunctionalRat p,
      computable_staircaseIndicatorFunctionalRat p⟩

/-- Every real staircase indicator belongs to $\mathcal{R}^{\mathrm{st}}$. -/
theorem staircaseIndicatorFunctional_isInClassRStaircase {L : ℕ}
    (p : GridPoint L × GridPoint L) :
    IsInClassRStaircase L (staircaseIndicatorFunctional p) := by
  have h := (staircaseIndicatorFunctionalRat_isInClassRRatStaircase p).toReal
  have heq : (fun u : GridSeq L ↦ (staircaseIndicatorFunctionalRat p u : ℝ)) =
      staircaseIndicatorFunctional p :=
    funext (coe_staircaseIndicatorFunctionalRat p)
  rwa [heq] at h

/-- Filtering `validGridPairsDesc L` by any Boolean predicate `P` agreeing with membership in a
valid staircase stack `s` on `p.2 ≤ p.1` recovers `s` exactly. -/
theorem filter_validGridPairsDesc_eq_of_isValidStaircase {L : ℕ}
    {s : List (GridPoint L × GridPoint L)} (hs : IsValidStaircaseStack s)
    (P : GridPoint L × GridPoint L → Bool)
    (hP : ∀ p, p.2 ≤ p.1 → (P p = true ↔ p ∈ s)) :
    (validGridPairsDesc L).filter P = s := by
  rcases isValidStaircaseStack_iff.mp hs with ⟨_, hmax, _, hle⟩
  have hs_pair : List.Pairwise (fun a b ↦ b.1 < a.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)) s :=
    (List.pairwise_map.mp hmax).imp Or.inl
  refine eq_of_pairwise_gridPairsDesc ((pairwise_validGridPairsDesc L).filter P) hs_pair fun p ↦ ?_
  rw [List.mem_filter, mem_validGridPairsDesc]
  refine ⟨fun ⟨hp_le, hPp⟩ ↦ (hP p hp_le).mp hPp, fun hps ↦ ?_⟩
  exact ⟨hle p hps, (hP p (hle p hps)).mpr hps⟩

/-- Applying `reconstructStack` to the rational staircase indicator table recovers
`staircaseStack u`. -/
@[simp]
theorem reconstructStack_staircaseIndicatorFunctionalRat {L : ℕ} (u : GridSeq L) :
    reconstructStack (fun p ↦ staircaseIndicatorFunctionalRat p u) = staircaseStack u := by
  rw [reconstructStack_def]
  refine filter_validGridPairsDesc_eq_of_isValidStaircase (staircaseStack_isValid u) _ fun p _ ↦ ?_
  rw [decide_eq_true_eq, staircaseIndicatorFunctionalRat_eq_one_iff]

/-- Lemma (`\label{lem:recon}`, rational staircase form): any `Primcodable` representation `R`
sufficient for $\mathcal{R}_{\mathbb{Q}}^{\mathrm{st}}$ computably reconstructs `staircaseStack`. -/
theorem staircaseStack_reconstruction {L : ℕ} {S : Type*} [Primcodable S] (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℚ, IsInClassRRatStaircase L F →
      ∃ g : S → ℚ, Computable g ∧ ∀ u : GridSeq L, F u = g (R u)) :
    ∃ Φ : S → List (GridPoint L × GridPoint L),
      Computable Φ ∧ ∀ u : GridSeq L, Φ (R u) = staircaseStack u := by
  choose g hg_comp hg_eq using fun p : GridPoint L × GridPoint L ↦
    hR (staircaseIndicatorFunctionalRat p)
      (staircaseIndicatorFunctionalRat_isInClassRRatStaircase p)
  refine ⟨fun s ↦ reconstructStack (fun p ↦ g p s), ?_, fun u ↦ ?_⟩
  · have hP : ∀ p : GridPoint L × GridPoint L,
        Computable (fun s : S ↦ decide (g p s = 1)) := by
      intro p
      have hdec : Primrec (fun q : ℚ ↦ decide (q = 1)) :=
        (Primrec.eq.comp Primrec.id (Primrec.const (1 : ℚ))).decide
      exact hdec.to_comp.comp (hg_comp p)
    exact computable_filter_list hP (validGridPairsDesc L)
  · dsimp only
    have hfun : (fun p ↦ g p (R u)) = (fun p ↦ staircaseIndicatorFunctionalRat p u) :=
      funext fun p ↦ (hg_eq p u).symm
    rw [hfun, reconstructStack_staircaseIndicatorFunctionalRat]

/-- Lemma (`\label{lem:recon}`, real staircase form): any `Primcodable` representation `R`
sufficient for $\mathcal{R}^{\mathrm{st}}$ computably reconstructs `staircaseStack`. -/
theorem staircaseStack_reconstruction_real {L : ℕ} {S : Type*} [Primcodable S] (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℝ, IsInClassRStaircase L F →
      ∃ g : S → ℕ → ℚ, Computable₂ g ∧
        ∀ (u : GridSeq L) (k : ℕ), |F u - (g (R u) k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ Φ : S → List (GridPoint L × GridPoint L),
      Computable Φ ∧ ∀ u : GridSeq L, Φ (R u) = staircaseStack u := by
  choose g hg_comp hg_approx using fun p : GridPoint L × GridPoint L ↦
    hR (staircaseIndicatorFunctional p) (staircaseIndicatorFunctional_isInClassRStaircase p)
  let P (p : GridPoint L × GridPoint L) (s : S) : Bool := ratGtHalfBool (g p s 2)
  have hP_comp : ∀ p : GridPoint L × GridPoint L, Computable (P p) := fun p ↦
    computable_ratGtHalfBool.comp ((hg_comp p).comp Computable.id (Computable.const 2))
  refine ⟨fun s ↦ (validGridPairsDesc L).filter (fun p ↦ P p s),
    computable_filter_list hP_comp (validGridPairsDesc L), fun u ↦ ?_⟩
  refine filter_validGridPairsDesc_eq_of_isValidStaircase (staircaseStack_isValid u)
    (fun p ↦ P p (R u)) fun p _ ↦ ?_
  dsimp only [P]
  have hap := hg_approx p u 2
  rw [staircaseIndicatorFunctional_def] at hap
  by_cases hmem : p ∈ staircaseStack u
  · simp only [hmem, ↓reduceIte] at hap
    simp [hmem, ratGtHalfBool_eq_true_of_near_one hap]
  · simp only [hmem, ↓reduceIte] at hap
    simp [hmem, ratGtHalfBool_eq_false_of_near_zero hap]

/-- Prefix-free complexity lower bound for any rational $\mathcal{R}^{\mathrm{st}}$-sufficient
representation `R`. -/
theorem stackComplexity_le_of_staircaseRepresentation {L : ℕ} {S : Type*} [Primcodable S]
    (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℚ, IsInClassRRatStaircase L F →
      ∃ g : S → ℚ, Computable g ∧ ∀ u : GridSeq L, F u = g (R u)) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (staircaseStack u) ≤ prefixComplexityEnc (R u) + C := by
  obtain ⟨Φ, hΦ_comp, hΦ_eq⟩ := staircaseStack_reconstruction R hR
  obtain ⟨C, hC⟩ := prefixComplexityEnc_map_le hΦ_comp
  refine ⟨C, fun u ↦ ?_⟩
  rw [stackComplexity_def, ← hΦ_eq u]
  exact hC (R u)

/-- Prefix-free complexity lower bound for any real $\mathcal{R}^{\mathrm{st}}$-sufficient
representation `R`. -/
theorem stackComplexity_le_of_staircaseRepresentation_real {L : ℕ} {S : Type*} [Primcodable S]
    (R : GridSeq L → S)
    (hR : ∀ F : GridSeq L → ℝ, IsInClassRStaircase L F →
      ∃ g : S → ℕ → ℚ, Computable₂ g ∧
        ∀ (u : GridSeq L) (k : ℕ), |F u - (g (R u) k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (staircaseStack u) ≤ prefixComplexityEnc (R u) + C := by
  obtain ⟨Φ, hΦ_comp, hΦ_eq⟩ := staircaseStack_reconstruction_real R hR
  obtain ⟨C, hC⟩ := prefixComplexityEnc_map_le hΦ_comp
  refine ⟨C, fun u ↦ ?_⟩
  rw [stackComplexity_def, ← hΦ_eq u]
  exact hC (R u)

end StaircaseReconstruction

/-! ### Part 2: Staircase Query Complexity and Minimality -/

section StaircaseMinimality

/-- A Kleene code `c` represents a total staircase rate-independent query functional on `GridSeq L`
if `c.eval (encode u)` halts for every `u` and depends on `u` only through `staircaseStack u`. -/
@[expose]
def IsRateIndependentStaircaseCode (L : ℕ) (c : Nat.Partrec.Code) : Prop :=
  (∀ u : GridSeq L, (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).Dom) ∧
    ∀ u v : GridSeq L, staircaseStack u = staircaseStack v →
      c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
        c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable v)

/-- Definitional characterization of `IsRateIndependentStaircaseCode`. -/
lemma isRateIndependentStaircaseCode_def (L : ℕ) (c : Nat.Partrec.Code) :
    IsRateIndependentStaircaseCode L c =
      ((∀ u : GridSeq L,
        (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).Dom) ∧
        ∀ u v : GridSeq L, staircaseStack u = staircaseStack v →
          c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
            c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable v)) := rfl

/-- Every computable staircase rate-independent functional `F : GridSeq L → β` is realized by a
Kleene code satisfying `IsRateIndependentStaircaseCode L`. -/
theorem exists_isRateIndependentStaircaseCode_of_computable {L : ℕ} {β : Type*} [Primcodable β]
    {F : GridSeq L → β} (hri : IsRateIndependentStaircase F) (hcomp : Computable F) :
    ∃ c : Nat.Partrec.Code, IsRateIndependentStaircaseCode L c ∧
      ∀ u : GridSeq L,
        c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
          Part.some (@Encodable.encode β Primcodable.toEncodable (F u)) := by
  have hcomp_enc : Computable (fun u : GridSeq L ↦
      @Encodable.encode β Primcodable.toEncodable (F u)) :=
    Primrec.encode.to_comp.comp hcomp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hcomp_enc.partrec
  have heval : ∀ u : GridSeq L,
      c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
        Part.some (@Encodable.encode β Primcodable.toEncodable (F u)) := by
    intro u
    have hu := congr_fun hc (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)
    simpa [Nat.Partrec.Code.eval_eq_rfindOpt] using hu
  refine ⟨c, ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩, heval⟩
  · rw [heval u]; trivial
  · rw [heval u, heval v, isRateIndependentStaircase_iff.mp hri u v huv]

/-- A binary program `p` answers all staircase $\mathcal{R}^{\mathrm{st}}$-queries for `u`. -/
@[expose]
def AnswersAllRStaircaseQueries (L : ℕ) (u : GridSeq L) (p : List Bool) : Prop :=
  ∀ c : Nat.Partrec.Code, IsRateIndependentStaircaseCode L c →
    Computability.univPrefixMachine p (encodeWord c) =
      (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).map
        Computability.natAsString

/-- Universal prefix-free machine evaluating any `IsRateIndependentStaircaseCode L c` from a
prefix-free description of `staircaseStack u` via `canonStaircaseSeq L`. -/
@[expose]
def staircaseQueryMachine (L : ℕ) (q y : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine q []).bind fun w ↦
    match decodeWord (List (GridPoint L × GridPoint L)) w, decodeWord Nat.Partrec.Code y with
    | some s, some c =>
      (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable
        (canonStaircaseSeq L s))).map Computability.natAsString
    | _, _ => Part.none

/-- `staircaseQueryMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_staircaseQueryMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (staircaseQueryMachine L) := by
  have huniv : Partrec (fun qy : List Bool × List Bool ↦
      Computability.univPrefixMachine qy.1 []) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const [])
  have hdecS : Partrec (fun a : (List Bool × List Bool) × List Bool ↦
      Part.ofOption (decodeWord (List (GridPoint L × GridPoint L)) a.2)) :=
    ((computable_decodeWord (List (GridPoint L × GridPoint L))).comp Computable.snd).ofOption
  have hdecC : Partrec (fun b : ((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L) ↦
      Part.ofOption (decodeWord Nat.Partrec.Code b.1.1.2)) :=
    ((computable_decodeWord Nat.Partrec.Code).comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst))).ofOption
  have heval : Partrec (fun d : (((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L)) × Nat.Partrec.Code ↦
      (d.2.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable
        (canonStaircaseSeq L d.1.2))).map Computability.natAsString) :=
    Partrec.map
      (Nat.Partrec.Code.eval_part.comp Computable.snd
        (Primrec.encode.to_comp.comp
          ((computable_canonStaircaseSeq L).comp (Computable.snd.comp Computable.fst))))
      (Computability.computable_natAsString.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (staircaseQueryMachine L) := by
    refine Computability.isPlainMachine_iff.mpr
      ((Partrec.bind huniv (Partrec.bind hdecS (Partrec.bind hdecC heval.to₂).to₂).to₂).of_eq
        fun ⟨q, y⟩ ↦ ?_)
    rw [staircaseQueryMachine]
    congr 1
    ext w
    rcases decodeWord (List (GridPoint L × GridPoint L)) w with _ | s
    · simp
    · rcases hc : decodeWord Nat.Partrec.Code y with _ | c <;> simp [hc]
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ q₁ hq₁ q₂ hq₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []
        q₁ hq₁.fst q₂ hq₂.fst hpref⟩

/-- Evaluation theorem for `staircaseQueryMachine` on `IsRateIndependentStaircaseCode`. -/
theorem staircaseQueryMachine_encodeWord {L : ℕ} {u : GridSeq L} {q : List Bool}
    (hq : encodeWord (staircaseStack u) ∈ Computability.univPrefixMachine q [])
    {c : Nat.Partrec.Code} (hc : IsRateIndependentStaircaseCode L c) :
    staircaseQueryMachine L q (encodeWord c) =
      (c.eval (@Encodable.encode (GridSeq L) Primcodable.toEncodable u)).map
        Computability.natAsString := by
  rw [staircaseQueryMachine, Part.eq_some_iff.mpr hq, Part.bind_some,
    decodeWord_encodeWord, decodeWord_encodeWord]
  dsimp only
  rw [hc.2 (canonStaircaseSeq L (staircaseStack u)) u
    (staircaseStack_canonStaircaseSeq (staircaseStack_isValid u))]

/-- Existence of a binary program answering all staircase queries for `u : GridSeq L`. -/
theorem exists_answersAllRStaircaseQueries (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, AnswersAllRStaircaseQueries L u p := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_staircaseQueryMachine L)
  obtain ⟨q, _, hq⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (staircaseStack u))
  refine ⟨π ++ q, fun c hc ↦ ?_⟩
  rw [hπ q (encodeWord c), staircaseQueryMachine_encodeWord hq hc]

lemma exists_len_answersAllRStaircaseQueries (L : ℕ) (u : GridSeq L) :
    ∃ m : ℕ, ∃ p : List Bool, p.length = m ∧ AnswersAllRStaircaseQueries L u p := by
  obtain ⟨p, hp⟩ := exists_answersAllRStaircaseQueries L u
  exact ⟨p.length, p, rfl, hp⟩

/-- Staircase $\mathcal{R}^{\mathrm{st}}$-query Kolmogorov complexity
$K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n})$. -/
@[expose]
noncomputable def queryComplexityRStaircase (L : ℕ) (u : GridSeq L) : ℕ :=
  @Nat.find (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRStaircaseQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRStaircaseQueries L u)

/-- Attainment of `queryComplexityRStaircase`. -/
theorem exists_prog_queryComplexityRStaircase (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, p.length = queryComplexityRStaircase L u ∧
      AnswersAllRStaircaseQueries L u p :=
  @Nat.find_spec (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRStaircaseQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRStaircaseQueries L u)

/-- Minimality of `queryComplexityRStaircase`. -/
theorem queryComplexityRStaircase_le {L : ℕ} {u : GridSeq L} {p : List Bool}
    (hp : AnswersAllRStaircaseQueries L u p) :
    queryComplexityRStaircase L u ≤ p.length :=
  @Nat.find_min' (fun m ↦ ∃ q : List Bool, q.length = m ∧ AnswersAllRStaircaseQueries L u q)
    (Classical.decPred _) (exists_len_answersAllRStaircaseQueries L u) p.length ⟨p, rfl, hp⟩

/-- Upper bound (`\label{cor:upper}`, staircase form):
$K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n}) \le K(\Pi_n^{\mathrm{st}}(u)) + O(1)$. -/
theorem queryComplexityRStaircase_le_stackComplexity_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      queryComplexityRStaircase L u ≤ stackComplexity (staircaseStack u) + C := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_staircaseQueryMachine L)
  refine ⟨π.length, fun u ↦ ?_⟩
  obtain ⟨q, hq_len, hq_mem⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (staircaseStack u))
  have hans : AnswersAllRStaircaseQueries L u (π ++ q) := fun c hc ↦ by
    rw [hπ q (encodeWord c), staircaseQueryMachine_encodeWord hq_mem hc]
  have hle := queryComplexityRStaircase_le hans
  rw [List.length_append, hq_len, ← prefixComplexityEnc_def, ← stackComplexity_def] at hle
  omega

/-- Chosen staircase rate-independent code computing `staircaseIndicatorFunctionalBool q`. -/
noncomputable def staircaseIndicatorCode (L : ℕ)
    (q : GridPoint L × GridPoint L) : Nat.Partrec.Code :=
  Classical.choose
    (exists_isRateIndependentStaircaseCode_of_computable
      (isRateIndependentStaircase_staircaseIndicatorFunctionalBool q)
      (computable_staircaseIndicatorFunctionalBool q))

private lemma isRateIndependentStaircaseCode_indicatorCode (L : ℕ)
    (q : GridPoint L × GridPoint L) :
    IsRateIndependentStaircaseCode L (staircaseIndicatorCode L q) :=
  (Classical.choose_spec
    (exists_isRateIndependentStaircaseCode_of_computable
      (isRateIndependentStaircase_staircaseIndicatorFunctionalBool q)
      (computable_staircaseIndicatorFunctionalBool q))).1

private lemma eval_staircaseIndicatorCode (L : ℕ) (q : GridPoint L × GridPoint L)
    (u : GridSeq L) :
    (staircaseIndicatorCode L q).eval
        (@Encodable.encode (GridSeq L) Primcodable.toEncodable u) =
      Part.some (@Encodable.encode Bool Primcodable.toEncodable
        (staircaseIndicatorFunctionalBool q u)) :=
  (Classical.choose_spec
    (exists_isRateIndependentStaircaseCode_of_computable
      (isRateIndependentStaircase_staircaseIndicatorFunctionalBool q)
      (computable_staircaseIndicatorFunctionalBool q))).2 u

/-- Sequentially queries `staircaseIndicatorCode L q` across `qs` using program `p`. -/
@[expose]
noncomputable def evalStaircaseIndicatorsMachine (L : ℕ) (p : List Bool) :
    List (GridPoint L × GridPoint L) → Part (List (GridPoint L × GridPoint L))
  | [] => Part.some []
  | q :: rest =>
    (Computability.univPrefixMachine p (encodeWord (staircaseIndicatorCode L q))).bind fun w ↦
      (evalStaircaseIndicatorsMachine L p rest).map fun tail ↦
        if decodeWord Bool w = some true then q :: tail else tail

private lemma partrec_evalStaircaseIndicatorsMachine (L : ℕ)
    (qs : List (GridPoint L × GridPoint L)) :
    Partrec (fun p : List Bool ↦ evalStaircaseIndicatorsMachine L p qs) := by
  induction qs with
  | nil => exact (Computable.const ([] : List (GridPoint L × GridPoint L))).partrec
  | cons q rest ih =>
    have hq : Partrec (fun p : List Bool ↦
        Computability.univPrefixMachine p (encodeWord (staircaseIndicatorCode L q))) :=
      Partrec₂.comp
        (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
        Computable.id (Computable.const (encodeWord (staircaseIndicatorCode L q)))
    have hrest : Partrec (fun pw : List Bool × List Bool ↦
        evalStaircaseIndicatorsMachine L pw.1 rest) :=
      ih.comp Computable.fst
    have hcond : Primrec (fun x : (List Bool × List Bool) × List (GridPoint L × GridPoint L) ↦
        decide (decodeWord Bool x.1.2 = some true)) :=
      (Primrec.eq.comp
        ((primrec_decodeWord Bool).comp (Primrec.snd.comp Primrec.fst))
        (Primrec.const (some true))).decide
    have hcomb : Computable₂ (fun (pw : List Bool × List Bool)
        (tail : List (GridPoint L × GridPoint L)) ↦
        if decodeWord Bool pw.2 = some true then q :: tail else tail) := by
      have hcomb1 : Primrec (fun x : (List Bool × List Bool) ×
          List (GridPoint L × GridPoint L) ↦
          if decodeWord Bool x.1.2 = some true then q :: x.2 else x.2) :=
        (Primrec.cond hcond
          (Primrec.list_cons.comp (Primrec.const q) Primrec.snd) Primrec.snd).of_eq fun x ↦ by
          by_cases h : decodeWord Bool x.1.2 = some true <;> simp [h]
      exact hcomb1.to_comp.to₂
    exact (Partrec.bind hq (Partrec.map hrest hcomb).to₂).of_eq fun _ ↦ rfl

private lemma evalStaircaseIndicatorsMachine_of_answersAll {L : ℕ} {u : GridSeq L}
    {p : List Bool} (hp : AnswersAllRStaircaseQueries L u p)
    (qs : List (GridPoint L × GridPoint L)) :
    evalStaircaseIndicatorsMachine L p qs =
      Part.some (qs.filter (fun q ↦ staircaseIndicatorFunctionalBool q u)) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    rw [evalStaircaseIndicatorsMachine,
      hp (staircaseIndicatorCode L q) (isRateIndependentStaircaseCode_indicatorCode L q),
      eval_staircaseIndicatorCode, Part.map_some, ← encodeWord_def, Part.bind_some, ih,
      Part.map_some, decodeWord_encodeWord, List.filter_cons]
    cases staircaseIndicatorFunctionalBool q u <;> simp

/-- Prefix-free reconstruction machine recovering `staircaseStack u` from any program `p`
satisfying `AnswersAllRStaircaseQueries L u p`. -/
@[expose]
noncomputable def staircaseReconPrefixMachine (L : ℕ) (p _ : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine p (encodeWord (staircaseIndicatorCode L (⊥, ⊥)))).bind
    fun _ ↦ (evalStaircaseIndicatorsMachine L p (validGridPairsDesc L)).map encodeWord

/-- `staircaseReconPrefixMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_staircaseReconPrefixMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (staircaseReconPrefixMachine L) := by
  have h0 : Partrec (fun py : List Bool × List Bool ↦
      Computability.univPrefixMachine py.1 (encodeWord (staircaseIndicatorCode L (⊥, ⊥)))) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const (encodeWord (staircaseIndicatorCode L (⊥, ⊥))))
  have h1 : Partrec (fun pyw : (List Bool × List Bool) × List Bool ↦
      (evalStaircaseIndicatorsMachine L pyw.1.1 (validGridPairsDesc L)).map encodeWord) :=
    Partrec.map
      ((partrec_evalStaircaseIndicatorsMachine L (validGridPairsDesc L)).comp
        (Computable.fst.comp Computable.fst))
      (computable_encodeWord.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (staircaseReconPrefixMachine L) :=
    Computability.isPlainMachine_iff.mpr ((Partrec.bind h0 h1.to₂).of_eq fun _ ↦ rfl)
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ p₁ hp₁ p₂ hp₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
        (encodeWord (staircaseIndicatorCode L (⊥, ⊥))) p₁ hp₁.fst p₂ hp₂.fst hpref⟩

/-- Lower bound (`\label{thm:main}`, staircase form):
$K(\Pi_n^{\mathrm{st}}(u)) \le K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n}) + O(1)$. -/
theorem stackComplexity_le_queryComplexityRStaircase_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (staircaseStack u) ≤ queryComplexityRStaircase L u + C := by
  obtain ⟨C, hC⟩ :=
    Computability.prefixComplexity_le_of_isPrefixFreeMachine
      (isPrefixFreeMachine_staircaseReconPrefixMachine L)
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨p, hp_len, hp_ans⟩ := exists_prog_queryComplexityRStaircase L u
  have heval : staircaseReconPrefixMachine L p [] = Part.some (encodeWord (staircaseStack u)) := by
    rw [staircaseReconPrefixMachine,
      hp_ans (staircaseIndicatorCode L (⊥, ⊥))
        (isRateIndependentStaircaseCode_indicatorCode L (⊥, ⊥)),
      eval_staircaseIndicatorCode, Part.map_some, Part.bind_some,
      evalStaircaseIndicatorsMachine_of_answersAll hp_ans (validGridPairsDesc L), Part.map_some,
      filter_validGridPairsDesc_eq_of_isValidStaircase (staircaseStack_isValid u)
        (fun q ↦ staircaseIndicatorFunctionalBool q u)
        (fun q _ ↦ staircaseIndicatorFunctionalBool_eq_true_iff)]
  have hmem : encodeWord (staircaseStack u) ∈ staircaseReconPrefixMachine L p [] := by
    rw [heval]
    exact Part.mem_some _
  have hle := hC p (encodeWord (staircaseStack u)) hmem
  rw [stackComplexity_def, prefixComplexityEnc_def, ← hp_len]
  exact hle

/-- Theorem (`\label{thm:main}`, staircase form):
$K(\Pi_n^{\mathrm{st}}(u)) \le K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n}) + C$ and
$K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n}) \le K(\Pi_n^{\mathrm{st}}(u)) + C$. -/
theorem staircaseStack_minimal_sufficient (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (staircaseStack u) ≤ queryComplexityRStaircase L u + C ∧
        queryComplexityRStaircase L u ≤ stackComplexity (staircaseStack u) + C := by
  obtain ⟨C₁, hC₁⟩ := stackComplexity_le_queryComplexityRStaircase_add L
  obtain ⟨C₂, hC₂⟩ := queryComplexityRStaircase_le_stackComplexity_add L
  refine ⟨max C₁ C₂, fun u ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ u).trans (Nat.add_le_add_left (le_max_left C₁ C₂) _)
  · exact (hC₂ u).trans (Nat.add_le_add_left (le_max_right C₁ C₂) _)

/-- Integer inequality form of `staircaseStack_minimal_sufficient`:
$K(\Pi_n^{\mathrm{st}}(u)) - C \le K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n}) \le
K(\Pi_n^{\mathrm{st}}(u)) + C$. -/
theorem staircaseStack_minimal_sufficient_int (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      (stackComplexity (staircaseStack u) : ℤ) - (C : ℤ) ≤
          (queryComplexityRStaircase L u : ℤ) ∧
        (queryComplexityRStaircase L u : ℤ) ≤
          (stackComplexity (staircaseStack u) : ℤ) + (C : ℤ) := by
  obtain ⟨C, hC⟩ := staircaseStack_minimal_sufficient L
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hC u
  omega

/-- Asymptotic equality form:
$K_{\mathcal{R}^{\mathrm{st}}}(u_{0:n}) =^+ K(\Pi_n^{\mathrm{st}}(u))$. -/
theorem asymptoticEq_queryComplexityRStaircase_stackComplexity (L : ℕ) :
    queryComplexityRStaircase L =⁺ (fun u : GridSeq L ↦ stackComplexity (staircaseStack u)) :=
  Computability.asymptoticEq_iff.mpr
    ⟨Computability.asymptoticLe_iff.mpr (queryComplexityRStaircase_le_stackComplexity_add L),
      Computability.asymptoticLe_iff.mpr (stackComplexity_le_queryComplexityRStaircase_add L)⟩

/-! #### Cauchy Real-Approximator Staircase Minimality -/

/-- A Kleene code `c` represents a real staircase functional `F ∈ IsInClassRStaircase L` via
Cauchy approximations depending on `u` only through `staircaseStack u`. -/
@[expose]
def IsRealClassRStaircaseCode (L : ℕ) (c : Nat.Partrec.Code) : Prop :=
  (∀ u v : GridSeq L, ∀ k : ℕ, staircaseStack u = staircaseStack v →
    c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
      c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (v, k))) ∧
  ∃ F : GridSeq L → ℝ, IsInClassRStaircase L F ∧
    ∀ (u : GridSeq L) (k : ℕ), ∃ q : ℚ,
      c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
        Part.some (@Encodable.encode ℚ Primcodable.toEncodable q) ∧
      |F u - (q : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))

/-- Every real staircase functional `F ∈ IsInClassRStaircase L` is realized by an
`IsRealClassRStaircaseCode L c`. -/
theorem exists_isRealClassRStaircaseCode_of_isInClassRStaircase {L : ℕ} {F : GridSeq L → ℝ}
    (hF : IsInClassRStaircase L F) :
    ∃ c : Nat.Partrec.Code, IsRealClassRStaircaseCode L c ∧
      ∃ g : GridSeq L → ℕ → ℚ, Computable₂ g ∧
        (∀ u k, |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ))) ∧
        (∀ u k,
          c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
            Part.some (@Encodable.encode ℚ Primcodable.toEncodable (g u k))) := by
  obtain ⟨f, hf_comp, hf_eq⟩ := staircase_sufficiency_real hF
  rcases isComputableRealStackFn_iff.mp hf_comp with ⟨g₀, hg₀_comp, hg₀_approx⟩
  let g : GridSeq L → ℕ → ℚ := fun u k ↦ g₀ (staircaseStack u) k
  have hg_comp : Computable₂ g :=
    (hg₀_comp.comp ((computable_staircaseStack L).comp Computable.fst) Computable.snd).to₂
  have hcomp_enc : Computable (fun uk : GridSeq L × ℕ ↦
      @Encodable.encode ℚ Primcodable.toEncodable (g uk.1 uk.2)) :=
    Primrec.encode.to_comp.comp hg_comp
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hcomp_enc.partrec
  have heval : ∀ (u : GridSeq L) (k : ℕ),
      c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
        Part.some (@Encodable.encode ℚ Primcodable.toEncodable (g u k)) := by
    intro u k
    have huk := congr_fun hc (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))
    simpa [Nat.Partrec.Code.eval_eq_rfindOpt] using huk
  have happrox : ∀ (u : GridSeq L) (k : ℕ), |F u - (g u k : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    intro u k
    rw [hf_eq u]
    exact hg₀_approx (staircaseStack u) k
  refine ⟨c, ⟨fun u v k huv ↦ ?_, F, hF, fun u k ↦ ⟨g u k, heval u k, happrox u k⟩⟩,
    g, hg_comp, happrox, heval⟩
  rw [heval u k, heval v k]
  dsimp only [g]
  rw [huv]

/-- A binary program `p` answers all Cauchy real staircase $\mathcal{R}^{\mathrm{st}}$-queries
for `u : GridSeq L`. -/
@[expose]
def AnswersAllRealRStaircaseQueries (L : ℕ) (u : GridSeq L) (p : List Bool) : Prop :=
  ∀ (c : Nat.Partrec.Code) (k : ℕ), IsRealClassRStaircaseCode L c →
    Computability.univPrefixMachine p (encodeWord (c, k)) =
      (c.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k))).map
        Computability.natAsString

/-- Universal query machine for Cauchy real staircase functionals. -/
@[expose]
def staircaseRealQueryMachine (L : ℕ) (q y : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine q []).bind fun w ↦
    match decodeWord (List (GridPoint L × GridPoint L)) w,
        decodeWord (Nat.Partrec.Code × ℕ) y with
    | some s, some ck =>
      (ck.1.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable
        (canonStaircaseSeq L s, ck.2))).map Computability.natAsString
    | _, _ => Part.none

/-- `staircaseRealQueryMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_staircaseRealQueryMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (staircaseRealQueryMachine L) := by
  have huniv : Partrec (fun qy : List Bool × List Bool ↦
      Computability.univPrefixMachine qy.1 []) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst (Computable.const [])
  have hdecS : Partrec (fun a : (List Bool × List Bool) × List Bool ↦
      Part.ofOption (decodeWord (List (GridPoint L × GridPoint L)) a.2)) :=
    ((computable_decodeWord (List (GridPoint L × GridPoint L))).comp Computable.snd).ofOption
  have hdecC : Partrec (fun b : ((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L) ↦
      Part.ofOption (decodeWord (Nat.Partrec.Code × ℕ) b.1.1.2)) :=
    ((computable_decodeWord (Nat.Partrec.Code × ℕ)).comp
      (Computable.snd.comp (Computable.fst.comp Computable.fst))).ofOption
  have heval : Partrec (fun d : (((List Bool × List Bool) × List Bool) ×
      List (GridPoint L × GridPoint L)) × (Nat.Partrec.Code × ℕ) ↦
      (d.2.1.eval (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable
        (canonStaircaseSeq L d.1.2, d.2.2))).map Computability.natAsString) :=
    Partrec.map
      (Nat.Partrec.Code.eval_part.comp (Computable.fst.comp Computable.snd)
        (Primrec.encode.to_comp.comp
          (((computable_canonStaircaseSeq L).comp (Computable.snd.comp Computable.fst)).pair
            (Computable.snd.comp Computable.snd))))
      (Computability.computable_natAsString.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (staircaseRealQueryMachine L) := by
    refine Computability.isPlainMachine_iff.mpr
      ((Partrec.bind huniv (Partrec.bind hdecS (Partrec.bind hdecC heval.to₂).to₂).to₂).of_eq
        fun ⟨q, y⟩ ↦ ?_)
    rw [staircaseRealQueryMachine]
    congr 1
    ext w
    rcases decodeWord (List (GridPoint L × GridPoint L)) w with _ | s
    · simp
    · rcases hc : decodeWord (Nat.Partrec.Code × ℕ) y with _ | ck <;> simp [hc]
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ q₁ hq₁ q₂ hq₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom []
        q₁ hq₁.fst q₂ hq₂.fst hpref⟩

private lemma exists_answersAllRealRStaircaseQueries (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, AnswersAllRealRStaircaseQueries L u p := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_staircaseRealQueryMachine L)
  obtain ⟨q, _, hq⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (staircaseStack u))
  refine ⟨π ++ q, fun c k hc ↦ ?_⟩
  rw [hπ q (encodeWord (c, k)), staircaseRealQueryMachine, Part.eq_some_iff.mpr hq,
    Part.bind_some, decodeWord_encodeWord, decodeWord_encodeWord]
  dsimp only
  rw [hc.1 (canonStaircaseSeq L (staircaseStack u)) u k
    (staircaseStack_canonStaircaseSeq (staircaseStack_isValid u))]

lemma exists_len_answersAllRealRStaircaseQueries (L : ℕ) (u : GridSeq L) :
    ∃ m : ℕ, ∃ p : List Bool, p.length = m ∧ AnswersAllRealRStaircaseQueries L u p := by
  obtain ⟨p, hp⟩ := exists_answersAllRealRStaircaseQueries L u
  exact ⟨p.length, p, rfl, hp⟩

/-- Cauchy real staircase query complexity
$K_{\mathcal{R}^{\mathrm{st}}}^{\mathbb{R}}(u_{0:n})$. -/
@[expose]
noncomputable def queryComplexityRealRStaircase (L : ℕ) (u : GridSeq L) : ℕ :=
  @Nat.find (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRealRStaircaseQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRealRStaircaseQueries L u)

private lemma exists_prog_queryComplexityRealRStaircase (L : ℕ) (u : GridSeq L) :
    ∃ p : List Bool, p.length = queryComplexityRealRStaircase L u ∧
      AnswersAllRealRStaircaseQueries L u p :=
  @Nat.find_spec (fun m ↦ ∃ p : List Bool, p.length = m ∧ AnswersAllRealRStaircaseQueries L u p)
    (Classical.decPred _) (exists_len_answersAllRealRStaircaseQueries L u)

private lemma queryComplexityRealRStaircase_le {L : ℕ} {u : GridSeq L} {p : List Bool}
    (hp : AnswersAllRealRStaircaseQueries L u p) :
    queryComplexityRealRStaircase L u ≤ p.length :=
  @Nat.find_min' (fun m ↦ ∃ q : List Bool, q.length = m ∧ AnswersAllRealRStaircaseQueries L u q)
    (Classical.decPred _) (exists_len_answersAllRealRStaircaseQueries L u) p.length ⟨p, rfl, hp⟩

/-- Upper bound for Cauchy real staircase query complexity:
$K_{\mathcal{R}^{\mathrm{st}}}^{\mathbb{R}}(u_{0:n}) \le K(\Pi_n^{\mathrm{st}}(u)) + O(1)$. -/
theorem queryComplexityRealRStaircase_le_stackComplexity_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      queryComplexityRealRStaircase L u ≤ stackComplexity (staircaseStack u) + C := by
  obtain ⟨π, hπ⟩ :=
    Computability.universal_univPrefixMachine (isPrefixFreeMachine_staircaseRealQueryMachine L)
  refine ⟨π.length, fun u ↦ ?_⟩
  obtain ⟨q, hq_len, hq_mem⟩ :=
    Computability.exists_prog_prefixComplexity (encodeWord (staircaseStack u))
  have hans : AnswersAllRealRStaircaseQueries L u (π ++ q) := fun c k hc ↦ by
    rw [hπ q (encodeWord (c, k)), staircaseRealQueryMachine, Part.eq_some_iff.mpr hq_mem,
      Part.bind_some, decodeWord_encodeWord, decodeWord_encodeWord]
    dsimp only
    rw [hc.1 (canonStaircaseSeq L (staircaseStack u)) u k
      (staircaseStack_canonStaircaseSeq (staircaseStack_isValid u))]
  have hle := queryComplexityRealRStaircase_le hans
  rw [List.length_append, hq_len, ← prefixComplexityEnc_def, ← stackComplexity_def] at hle
  omega

/-- Chosen Cauchy real code for `staircaseIndicatorFunctional q`. -/
noncomputable def staircaseIndicatorRealCode (L : ℕ)
    (q : GridPoint L × GridPoint L) : Nat.Partrec.Code :=
  Classical.choose
    (exists_isRealClassRStaircaseCode_of_isInClassRStaircase
      (staircaseIndicatorFunctional_isInClassRStaircase q))

private lemma isRealClassRStaircaseCode_indicatorRealCode (L : ℕ)
    (q : GridPoint L × GridPoint L) :
    IsRealClassRStaircaseCode L (staircaseIndicatorRealCode L q) :=
  (Classical.choose_spec
    (exists_isRealClassRStaircaseCode_of_isInClassRStaircase
      (staircaseIndicatorFunctional_isInClassRStaircase q))).1

private lemma eval_staircaseIndicatorRealCode_two (L : ℕ)
    (q : GridPoint L × GridPoint L) (u : GridSeq L) :
    ∃ r : ℚ,
      (staircaseIndicatorRealCode L q).eval
          (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, 2)) =
        Part.some (@Encodable.encode ℚ Primcodable.toEncodable r) ∧
      ratGtHalfBool r = staircaseIndicatorFunctionalBool q u := by
  let hspec := (isRealClassRStaircaseCode_indicatorRealCode L q).2
  let F' := hspec.choose
  obtain ⟨r, hr_eval, hr_approx⟩ := hspec.choose_spec.2 u 2
  have hind : F' u = staircaseIndicatorFunctional q u := by
    obtain ⟨_, g, _, hg_approx, hg_eval⟩ :=
      Classical.choose_spec
        (exists_isRealClassRStaircaseCode_of_isInClassRStaircase
          (staircaseIndicatorFunctional_isInClassRStaircase q))
    change ∀ u k,
        (staircaseIndicatorRealCode L q).eval
            (@Encodable.encode (GridSeq L × ℕ) Primcodable.toEncodable (u, k)) =
          Part.some (@Encodable.encode ℚ Primcodable.toEncodable (g u k)) at hg_eval
    by_contra hne
    have hpos : (0 : ℝ) < |F' u - staircaseIndicatorFunctional q u| / 2 :=
      div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨q', hq'1, hq'2⟩ := hspec.choose_spec.2 u k
    rw [hg_eval u k, Part.some_inj] at hq'1
    have hrat_eq : q' = g u k :=
      ((@Encodable.encode_injective ℚ Primcodable.toEncodable).eq_iff.mp hq'1).symm
    rw [hrat_eq] at hq'2
    have h2' := hg_approx u k
    have hpow : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
      rw [one_div, inv_pow, ← zpow_natCast, ← zpow_neg]
    rw [hpow] at hq'2 h2'
    have htri : |F' u - staircaseIndicatorFunctional q u| ≤
        |F' u - (g u k : ℝ)| + |(g u k : ℝ) - staircaseIndicatorFunctional q u| :=
      abs_sub_le _ _ _
    rw [abs_sub_comm (g u k : ℝ)] at htri
    linarith
  change |F' u - (r : ℝ)| ≤ (2 : ℝ) ^ (-(2 : ℤ)) at hr_approx
  rw [hind, staircaseIndicatorFunctional_def] at hr_approx
  refine ⟨r, hr_eval, ?_⟩
  by_cases hmem : q ∈ staircaseStack u
  · simp only [hmem, ↓reduceIte] at hr_approx
    simp [hmem, ratGtHalfBool_eq_true_of_near_one hr_approx]
  · simp only [hmem, ↓reduceIte] at hr_approx
    rw [ratGtHalfBool_eq_false_of_near_zero hr_approx,
      staircaseIndicatorFunctionalBool_eq_false_iff.mpr hmem]

/-- Sequentially queries `staircaseIndicatorRealCode L q` at precision `2` across `qs`. -/
@[expose]
noncomputable def evalRealStaircaseIndicatorsMachine (L : ℕ) (p : List Bool) :
    List (GridPoint L × GridPoint L) → Part (List (GridPoint L × GridPoint L))
  | [] => Part.some []
  | q :: rest =>
    (Computability.univPrefixMachine p
      (encodeWord (staircaseIndicatorRealCode L q, (2 : ℕ)))).bind fun w ↦
      (evalRealStaircaseIndicatorsMachine L p rest).map fun tail ↦
        match decodeWord ℚ w with
        | some r => if ratGtHalfBool r then q :: tail else tail
        | none => tail

private def decodeRatGtHalfSt (w : List Bool) : Bool :=
  match decodeWord ℚ w with
  | some r => ratGtHalfBool r
  | none => false

private lemma computable_decodeRatGtHalfSt : Computable decodeRatGtHalfSt :=
  (Computable.option_casesOn (computable_decodeWord ℚ) (Computable.const false)
    (computable_ratGtHalfBool.comp Computable.snd).to₂).of_eq fun w ↦ by
    dsimp only [decodeRatGtHalfSt]
    cases decodeWord ℚ w <;> rfl

private lemma partrec_evalRealStaircaseIndicatorsMachine (L : ℕ)
    (qs : List (GridPoint L × GridPoint L)) :
    Partrec (fun p : List Bool ↦ evalRealStaircaseIndicatorsMachine L p qs) := by
  induction qs with
  | nil => exact (Computable.const ([] : List (GridPoint L × GridPoint L))).partrec
  | cons q rest ih =>
    have hq : Partrec (fun p : List Bool ↦
        Computability.univPrefixMachine p
          (encodeWord (staircaseIndicatorRealCode L q, (2 : ℕ)))) :=
      Partrec₂.comp
        (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
        Computable.id (Computable.const (encodeWord (staircaseIndicatorRealCode L q, (2 : ℕ))))
    have hrest : Partrec (fun pw : List Bool × List Bool ↦
        evalRealStaircaseIndicatorsMachine L pw.1 rest) :=
      ih.comp Computable.fst
    have hcomb : Computable₂ (fun (pw : List Bool × List Bool)
        (tail : List (GridPoint L × GridPoint L)) ↦
        match decodeWord ℚ pw.2 with
        | some r => if ratGtHalfBool r then q :: tail else tail
        | none => tail) := by
      have hcond : Computable (fun x : (List Bool × List Bool) ×
          List (GridPoint L × GridPoint L) ↦ decodeRatGtHalfSt x.1.2) :=
        computable_decodeRatGtHalfSt.comp (Computable.snd.comp Computable.fst)
      have hite : Computable (fun x : (List Bool × List Bool) ×
          List (GridPoint L × GridPoint L) ↦
          bif decodeRatGtHalfSt x.1.2 then q :: x.2 else x.2) :=
        Computable.cond hcond
          (Primrec.list_cons.to_comp.comp (Computable.const q) Computable.snd)
          Computable.snd
      refine Computable₂.mk (hite.of_eq fun x ↦ ?_)
      dsimp only [decodeRatGtHalfSt]
      cases decodeWord ℚ x.1.2 with
      | none => rfl
      | some r =>
        dsimp only
        cases ratGtHalfBool r <;> rfl
    exact (Partrec.bind hq (Partrec.map hrest hcomb).to₂).of_eq fun _ ↦ rfl

private lemma evalRealStaircaseIndicatorsMachine_of_answersAll {L : ℕ} {u : GridSeq L}
    {p : List Bool} (hp : AnswersAllRealRStaircaseQueries L u p)
    (qs : List (GridPoint L × GridPoint L)) :
    evalRealStaircaseIndicatorsMachine L p qs =
      Part.some (qs.filter (fun q ↦ staircaseIndicatorFunctionalBool q u)) := by
  induction qs with
  | nil => rfl
  | cons q rest ih =>
    obtain ⟨r, hr_eval, hr_bool⟩ := eval_staircaseIndicatorRealCode_two L q u
    rw [evalRealStaircaseIndicatorsMachine, hp (staircaseIndicatorRealCode L q) 2
      (isRealClassRStaircaseCode_indicatorRealCode L q), hr_eval, Part.map_some,
      ← encodeWord_def, Part.bind_some, ih, Part.map_some, decodeWord_encodeWord,
      List.filter_cons]
    dsimp only
    rw [hr_bool]

/-- Prefix-free reconstruction machine for Cauchy real staircase queries. -/
@[expose]
noncomputable def staircaseReconRealPrefixMachine (L : ℕ) (p _ : List Bool) : Part (List Bool) :=
  (Computability.univPrefixMachine p
    (encodeWord (staircaseIndicatorRealCode L (⊥, ⊥), (2 : ℕ)))).bind fun _ ↦
    (evalRealStaircaseIndicatorsMachine L p (validGridPairsDesc L)).map encodeWord

/-- `staircaseReconRealPrefixMachine L` is a prefix-free machine. -/
theorem isPrefixFreeMachine_staircaseReconRealPrefixMachine (L : ℕ) :
    Computability.IsPrefixFreeMachine (staircaseReconRealPrefixMachine L) := by
  have h0 : Partrec (fun py : List Bool × List Bool ↦
      Computability.univPrefixMachine py.1
        (encodeWord (staircaseIndicatorRealCode L (⊥, ⊥), (2 : ℕ)))) :=
    Partrec₂.comp
      (Computability.isPlainMachine_iff.mp Computability.isPlainMachine_univPrefixMachine)
      Computable.fst
      (Computable.const (encodeWord (staircaseIndicatorRealCode L (⊥, ⊥), (2 : ℕ))))
  have h1 : Partrec (fun pyw : (List Bool × List Bool) × List Bool ↦
      (evalRealStaircaseIndicatorsMachine L pyw.1.1 (validGridPairsDesc L)).map encodeWord) :=
    Partrec.map
      ((partrec_evalRealStaircaseIndicatorsMachine L (validGridPairsDesc L)).comp
        (Computable.fst.comp Computable.fst))
      (computable_encodeWord.comp Computable.snd).to₂
  have hplain : Computability.IsPlainMachine (staircaseReconRealPrefixMachine L) :=
    Computability.isPlainMachine_iff.mpr ((Partrec.bind h0 h1.to₂).of_eq fun _ ↦ rfl)
  exact Computability.isPrefixFreeMachine_iff.mpr
    ⟨hplain, fun _ p₁ hp₁ p₂ hp₂ hpref ↦
      Computability.isPrefixFreeMachine_univPrefixMachine.isPrefixFree_dom
        (encodeWord (staircaseIndicatorRealCode L (⊥, ⊥), (2 : ℕ)))
        p₁ hp₁.fst p₂ hp₂.fst hpref⟩

/-- Lower bound for Cauchy real staircase query complexity:
$K(\Pi_n^{\mathrm{st}}(u)) \le K_{\mathcal{R}^{\mathrm{st}}}^{\mathbb{R}}(u_{0:n}) + O(1)$. -/
theorem stackComplexity_le_queryComplexityRealRStaircase_add (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (staircaseStack u) ≤ queryComplexityRealRStaircase L u + C := by
  obtain ⟨C, hC⟩ :=
    Computability.prefixComplexity_le_of_isPrefixFreeMachine
      (isPrefixFreeMachine_staircaseReconRealPrefixMachine L)
  refine ⟨C, fun u ↦ ?_⟩
  obtain ⟨p, hp_len, hp_ans⟩ := exists_prog_queryComplexityRealRStaircase L u
  obtain ⟨r, hr_eval, _⟩ := eval_staircaseIndicatorRealCode_two L (⊥, ⊥) u
  have heval :
      staircaseReconRealPrefixMachine L p [] = Part.some (encodeWord (staircaseStack u)) := by
    rw [staircaseReconRealPrefixMachine,
      hp_ans (staircaseIndicatorRealCode L (⊥, ⊥)) 2
        (isRealClassRStaircaseCode_indicatorRealCode L (⊥, ⊥)),
      hr_eval, Part.map_some, Part.bind_some,
      evalRealStaircaseIndicatorsMachine_of_answersAll hp_ans (validGridPairsDesc L),
      Part.map_some,
      filter_validGridPairsDesc_eq_of_isValidStaircase (staircaseStack_isValid u)
        (fun q ↦ staircaseIndicatorFunctionalBool q u)
        (fun q _ ↦ staircaseIndicatorFunctionalBool_eq_true_iff)]
  have hmem : encodeWord (staircaseStack u) ∈ staircaseReconRealPrefixMachine L p [] := by
    rw [heval]
    exact Part.mem_some _
  have hle := hC p (encodeWord (staircaseStack u)) hmem
  rw [stackComplexity_def, prefixComplexityEnc_def, ← hp_len]
  exact hle

/-- Two-sided minimality theorem in the Cauchy real
staircase query complexity model:
$K(\Pi_n^{\mathrm{st}}(u)) - C \le K_{\mathcal{R}^{\mathrm{st}}}^{\mathbb{R}}(u_{0:n}) \le
K(\Pi_n^{\mathrm{st}}(u)) + C$. -/
theorem staircaseStack_minimal_sufficient_realR (L : ℕ) :
    ∃ C : ℕ, ∀ u : GridSeq L,
      stackComplexity (staircaseStack u) ≤ queryComplexityRealRStaircase L u + C ∧
        queryComplexityRealRStaircase L u ≤ stackComplexity (staircaseStack u) + C := by
  obtain ⟨C₁, hC₁⟩ := stackComplexity_le_queryComplexityRealRStaircase_add L
  obtain ⟨C₂, hC₂⟩ := queryComplexityRealRStaircase_le_stackComplexity_add L
  refine ⟨max C₁ C₂, fun u ↦ ⟨?_, ?_⟩⟩
  · exact (hC₁ u).trans (Nat.add_le_add_left (le_max_left C₁ C₂) _)
  · exact (hC₂ u).trans (Nat.add_le_add_left (le_max_right C₁ C₂) _)

/-- Asymptotic equality form:
$K_{\mathcal{R}^{\mathrm{st}}}^{\mathbb{R}}(u_{0:n}) =^+ K(\Pi_n^{\mathrm{st}}(u))$. -/
theorem asymptoticEq_queryComplexityRealRStaircase_stackComplexity (L : ℕ) :
    queryComplexityRealRStaircase L =⁺
      (fun u : GridSeq L ↦ stackComplexity (staircaseStack u)) :=
  Computability.asymptoticEq_iff.mpr
    ⟨Computability.asymptoticLe_iff.mpr (queryComplexityRealRStaircase_le_stackComplexity_add L),
      Computability.asymptoticLe_iff.mpr (stackComplexity_le_queryComplexityRealRStaircase_add L)⟩

end StaircaseMinimality

/-! ### Part 3: Section 5 Discussion — Horizon-Length Independence and Non-Vacuity Witnesses -/

section DiscussionAndWitnesses

private lemma foldl_stackStep_of_nondecreasing {L : ℕ} (xs : List (GridPoint L))
    (st : StackState L) (htop : st.topPairs = []) (hpm : st.pendingMax = none)
    (hmono : List.Pairwise (· ≤ ·) (st.ePrev :: xs)) :
    (xs.foldl stackStep st).topPairs = [] ∧
      (xs.foldl stackStep st).pendingMax = none := by
  induction xs generalizing st with
  | nil => exact ⟨htop, hpm⟩
  | cons y rest ih =>
    have hle : st.ePrev ≤ y := (List.pairwise_cons.mp hmono).1 y (by simp)
    have hstep : (stackStep st y).topPairs = [] ∧ (stackStep st y).pendingMax = none ∧
        (stackStep st y).ePrev = y := by
      rw [stackStep_def]
      by_cases heq : y = st.ePrev
      · simp [heq, htop, hpm]
      · have hlt : st.ePrev < y := lt_of_le_of_ne hle (Ne.symm heq)
        have hnlt : ¬ (y < st.ePrev) := not_lt_of_gt hlt
        simp only [heq, ↓reduceIte]
        cases st.dir with
        | flat => simp [hlt, htop, hpm]
        | up => simp [hlt, htop, hpm]
        | down => simp [hnlt, hpm, htop]
    have hrest : List.Pairwise (· ≤ ·) ((stackStep st y).ePrev :: rest) := by
      rw [hstep.2.2]
      exact hmono.tail
    exact ih (stackStep st y) hstep.1 hstep.2.1 hrest

/-- Every monotone non-decreasing finite discrete sequence `u : Fin (n + 1) → GridPoint L` has
empty extremum stack `extremumStack (GridSeq.ofFn u) = []` (Section 5.3). -/
theorem extremumStack_of_monotone {L n : ℕ} {u : Fin (n + 1) → GridPoint L} (hu : Monotone u) :
    extremumStack (GridSeq.ofFn u) = [] := by
  have hmono_list : List.Pairwise (· ≤ ·) (GridSeq.ofFn u).toList := by
    rw [GridSeq.ofFn_def, List.pairwise_ofFn]
    intro i j hij
    exact hu hij.le
  have hcons : (GridSeq.ofFn u).toList = (GridSeq.ofFn u).head :: (GridSeq.ofFn u).tail := by
    rcases GridSeq.ofFn u with ⟨_ | ⟨x, xs⟩, hne⟩
    · exact False.elim (hne rfl)
    · rfl
  rw [hcons] at hmono_list
  have hres := foldl_stackStep_of_nondecreasing (GridSeq.ofFn u).tail
    ⟨[], none, (GridSeq.ofFn u).head, .flat⟩ rfl rfl hmono_list
  rw [extremumStack_def, runStack_def, finalizeStack_def]
  rw [hres.2]
  simp [hres.1]

/-- Monotone ascending run sequence of order `n` (length `n + 1`) at grid resolution `L`:
$u_i = \min(i, L) / L \in \mathcal{G}_L$. -/
@[expose]
def monotoneRunSeq (L n : ℕ) : GridSeq L :=
  GridSeq.ofFn fun i : Fin (n + 1) ↦
    ⟨⟨min i.1 L, Nat.lt_succ_of_le (min_le_right i.1 L)⟩⟩

/-- `(monotoneRunSeq L n).order = n`. -/
@[simp]
lemma order_monotoneRunSeq (L n : ℕ) : (monotoneRunSeq L n).order = n := by
  rw [monotoneRunSeq, GridSeq.order_ofFn]

/-- `monotoneRunSeq L n` is monotonically non-decreasing in time. -/
lemma monotone_monotoneRunSeq (L n : ℕ) :
    Monotone fun i : Fin (n + 1) ↦
      (⟨⟨min i.1 L, Nat.lt_succ_of_le (min_le_right i.1 L)⟩⟩ : GridPoint L) := by
  intro i j hij
  exact min_le_min_right L hij

/-- For every `L` and arbitrarily large horizon `n`, `extremumStack (monotoneRunSeq L n) = []`. -/
@[simp]
theorem extremumStack_monotoneRunSeq (L n : ℕ) :
    extremumStack (monotoneRunSeq L n) = [] :=
  extremumStack_of_monotone (monotone_monotoneRunSeq L n)

/-- Antitone run sequence `[1, 0, 0, ..., 0]` of order `n + 1` (length `n + 2`) at grid resolution
`L`. -/
@[expose]
def monotoneDescRunSeq (L n : ℕ) : GridSeq L :=
  ⟨(⊤ : GridPoint L) :: List.replicate (n + 1) (⊥ : GridPoint L), by simp⟩

/-- `(monotoneDescRunSeq L n).order = n + 1`. -/
@[simp]
lemma order_monotoneDescRunSeq (L n : ℕ) : (monotoneDescRunSeq L n).order = n + 1 := by
  rw [GridSeq.order_def, monotoneDescRunSeq]
  simp

private lemma foldl_stackStep_replicate_bot {L : ℕ} (k : ℕ) (M : GridPoint L) :
    (List.replicate k (⊥ : GridPoint L)).foldl stackStep ⟨[], some M, ⊥, .down⟩ =
      ⟨[], some M, ⊥, .down⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.foldl_cons]
    have hst : stackStep ⟨[], some M, ⊥, .down⟩ (⊥ : GridPoint L) = ⟨[], some M, ⊥, .down⟩ := by
      rw [stackStep_def]; simp
    rw [hst, ih]

/-- For every `0 < L` and every `n : ℕ`, `extremumStack (monotoneDescRunSeq L n) = [(⊤, ⊥)]`. -/
@[simp]
theorem extremumStack_monotoneDescRunSeq {L : ℕ} (hL : 0 < L) (n : ℕ) :
    extremumStack (monotoneDescRunSeq L n) = [((⊤ : GridPoint L), (⊥ : GridPoint L))] := by
  have hbot_lt_top : (⊥ : GridPoint L) < (⊤ : GridPoint L) := by
    rw [GridPoint.lt_iff_index]
    exact hL
  have hstep0 :
      stackStep ⟨[], none, (⊤ : GridPoint L), .flat⟩ (⊥ : GridPoint L) =
        ⟨[], some (⊤ : GridPoint L), (⊥ : GridPoint L), .down⟩ := by
    rw [stackStep_def]
    simp [ne_of_lt hbot_lt_top, not_lt_of_gt hbot_lt_top]
  rw [extremumStack_def, runStack_def, monotoneDescRunSeq, GridSeq.head_def, GridSeq.tail_def,
    List.head_cons, List.tail_cons, List.replicate_succ, List.foldl_cons, hstep0,
    foldl_stackStep_replicate_bot n ⊤, finalizeStack_def]
  dsimp only
  rw [popWhileMin_nil]
  simp

/-- For every `0 < L` and every `n : ℕ`, `staircaseStack (monotoneDescRunSeq L n) = [(⊤, ⊥)]`. -/
@[simp]
theorem staircaseStack_monotoneDescRunSeq {L : ℕ} (hL : 0 < L) (n : ℕ) :
    staircaseStack (monotoneDescRunSeq L n) = [((⊤ : GridPoint L), (⊥ : GridPoint L))] := by
  have hbot_lt_top : (⊥ : GridPoint L) < (⊤ : GridPoint L) := by
    rw [GridPoint.lt_iff_index]
    exact hL
  have hstep0 :
      stackStep ⟨[], none, (⊤ : GridPoint L), .flat⟩ (⊥ : GridPoint L) =
        ⟨[], some (⊤ : GridPoint L), (⊥ : GridPoint L), .down⟩ := by
    rw [stackStep_def]
    simp [ne_of_lt hbot_lt_top, not_lt_of_gt hbot_lt_top]
  rw [staircaseStack_def, runStack_def, monotoneDescRunSeq, GridSeq.head_def, GridSeq.tail_def,
    List.head_cons, List.tail_cons, List.replicate_succ, List.foldl_cons, hstep0,
    foldl_stackStep_replicate_bot n ⊤, finalizeStaircase_def]
  dsimp only
  rw [popWhileMin_nil]
  simp

/-- `queryComplexityR` depends on `u` only through `extremumStack u`. -/
lemma queryComplexityR_eq_of_extremumStack_eq {L : ℕ} {u v : GridSeq L}
    (h : extremumStack u = extremumStack v) :
    queryComplexityR L u = queryComplexityR L v := by
  have hequiv : ∀ p : List Bool, AnswersAllRQueries L u p ↔ AnswersAllRQueries L v p := by
    intro p
    refine ⟨fun hu c hc ↦ ?_, fun hv c hc ↦ ?_⟩
    · rw [← hc.2 u v h]; exact hu c hc
    · rw [hc.2 u v h]; exact hv c hc
  apply le_antisymm
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityR L v
    exact hp_len ▸ queryComplexityR_le ((hequiv p).mpr hp)
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityR L u
    exact hp_len ▸ queryComplexityR_le ((hequiv p).mp hp)

/-- `queryComplexityRealR` depends on `u` only through `extremumStack u`. -/
lemma queryComplexityRealR_eq_of_extremumStack_eq {L : ℕ} {u v : GridSeq L}
    (h : extremumStack u = extremumStack v) :
    queryComplexityRealR L u = queryComplexityRealR L v := by
  have hequiv : ∀ p : List Bool, AnswersAllRealRQueries L u p ↔ AnswersAllRealRQueries L v p := by
    intro p
    refine ⟨fun hu c k hc ↦ ?_, fun hv c k hc ↦ ?_⟩
    · rw [← hc.1 u v k h]; exact hu c k hc
    · rw [hc.1 u v k h]; exact hv c k hc
  apply le_antisymm
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityRealR L v
    exact hp_len ▸ queryComplexityRealR_le ((hequiv p).mpr hp)
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityRealR L u
    exact hp_len ▸ queryComplexityRealR_le ((hequiv p).mp hp)

/-- `queryComplexityRStaircase` depends on `u` only through `staircaseStack u`. -/
lemma queryComplexityRStaircase_eq_of_staircaseStack_eq {L : ℕ} {u v : GridSeq L}
    (h : staircaseStack u = staircaseStack v) :
    queryComplexityRStaircase L u = queryComplexityRStaircase L v := by
  have hequiv : ∀ p : List Bool,
      AnswersAllRStaircaseQueries L u p ↔ AnswersAllRStaircaseQueries L v p := by
    intro p
    refine ⟨fun hu c hc ↦ ?_, fun hv c hc ↦ ?_⟩
    · rw [← hc.2 u v h]; exact hu c hc
    · rw [hc.2 u v h]; exact hv c hc
  apply le_antisymm
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityRStaircase L v
    exact hp_len ▸ queryComplexityRStaircase_le ((hequiv p).mpr hp)
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityRStaircase L u
    exact hp_len ▸ queryComplexityRStaircase_le ((hequiv p).mp hp)

/-- `queryComplexityRealRStaircase` depends on `u` only through `staircaseStack u`. -/
lemma queryComplexityRealRStaircase_eq_of_staircaseStack_eq {L : ℕ} {u v : GridSeq L}
    (h : staircaseStack u = staircaseStack v) :
    queryComplexityRealRStaircase L u = queryComplexityRealRStaircase L v := by
  have hequiv : ∀ p : List Bool,
      AnswersAllRealRStaircaseQueries L u p ↔ AnswersAllRealRStaircaseQueries L v p := by
    intro p
    refine ⟨fun hu c k hc ↦ ?_, fun hv c k hc ↦ ?_⟩
    · rw [← hc.1 u v k h]; exact hu c k hc
    · rw [hc.1 u v k h]; exact hv c k hc
  apply le_antisymm
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityRealRStaircase L v
    exact hp_len ▸ queryComplexityRealRStaircase_le ((hequiv p).mpr hp)
  · obtain ⟨p, hp_len, hp⟩ := exists_prog_queryComplexityRealRStaircase L u
    exact hp_len ▸ queryComplexityRealRStaircase_le ((hequiv p).mp hp)

/-- Section 5.3 horizon-length independence: for arbitrarily long monotone runs
`monotoneRunSeq L n`, both `queryComplexityR` and `queryComplexityRealR` stay constant
(independent of the sequence horizon `n`). -/
theorem queryComplexityR_monotoneRunSeq_eq (L n : ℕ) :
    queryComplexityR L (monotoneRunSeq L n) = queryComplexityR L (monotoneRunSeq L 0) ∧
      queryComplexityRealR L (monotoneRunSeq L n) =
        queryComplexityRealR L (monotoneRunSeq L 0) :=
  ⟨queryComplexityR_eq_of_extremumStack_eq (by simp),
    queryComplexityRealR_eq_of_extremumStack_eq (by simp)⟩

/-- Section 5.3 horizon-length independence on antitone runs `monotoneDescRunSeq L n`:
for `0 < L`, all four query complexities (`queryComplexityR`, `queryComplexityRealR`,
`queryComplexityRStaircase`, `queryComplexityRealRStaircase`) remain constant independent of `n`,
while `(monotoneDescRunSeq L n).order = n + 1` grows without bound. -/
theorem queryComplexityRStaircase_monotoneDescRunSeq_eq {L : ℕ} (hL : 0 < L) (n : ℕ) :
    (monotoneDescRunSeq L n).order = n + 1 ∧
      queryComplexityR L (monotoneDescRunSeq L n) = queryComplexityR L (monotoneDescRunSeq L 0) ∧
      queryComplexityRealR L (monotoneDescRunSeq L n) =
        queryComplexityRealR L (monotoneDescRunSeq L 0) ∧
      queryComplexityRStaircase L (monotoneDescRunSeq L n) =
        queryComplexityRStaircase L (monotoneDescRunSeq L 0) ∧
      queryComplexityRealRStaircase L (monotoneDescRunSeq L n) =
        queryComplexityRealRStaircase L (monotoneDescRunSeq L 0) :=
  ⟨order_monotoneDescRunSeq L n,
    queryComplexityR_eq_of_extremumStack_eq
      ((extremumStack_monotoneDescRunSeq hL n).trans (extremumStack_monotoneDescRunSeq hL 0).symm),
    queryComplexityRealR_eq_of_extremumStack_eq
      ((extremumStack_monotoneDescRunSeq hL n).trans (extremumStack_monotoneDescRunSeq hL 0).symm),
    queryComplexityRStaircase_eq_of_staircaseStack_eq
      ((staircaseStack_monotoneDescRunSeq hL n).trans
        (staircaseStack_monotoneDescRunSeq hL 0).symm),
    queryComplexityRealRStaircase_eq_of_staircaseStack_eq
      ((staircaseStack_monotoneDescRunSeq hL n).trans
        (staircaseStack_monotoneDescRunSeq hL 0).symm)⟩

/-- Non-degenerate multi-loop input sequence `[1, 0, 2/3, 1/3]` on `GridSeq 3` (`L = 3 ≥ 2`),
yielding nested two-loop extremum stack `[(1, 0), (2/3, 1/3)]`. -/
@[expose]
def multiLoopWitnessSeq : GridSeq 3 :=
  canonGridSeq 3
    [(⟨⟨3, by omega⟩⟩, ⟨⟨0, by omega⟩⟩), (⟨⟨2, by omega⟩⟩, ⟨⟨1, by omega⟩⟩)]

/-- Non-vacuity witness on the intended domain (`L = 3 ≥ 2`): `multiLoopWitnessSeq` produces a
nested two-loop valid extremum stack of depth `2`, witnessing simultaneously `IsValidExtremumStack`,
`indicatorFunctional ∈ IsInClassR`, the depth bound `2 ≤ 3 / 2 + 1`, and the two-sided
Theorem `\label{thm:main}` bounds. -/
theorem exists_intendedDomain_multiLoop_witness :
    ∃ (L : ℕ) (u : GridSeq L), 2 ≤ L ∧
      (extremumStack u).length = 2 ∧
      IsValidExtremumStack (extremumStack u) ∧
      (∀ p : GridPoint L × GridPoint L, IsInClassR L (indicatorFunctional p)) ∧
      ∃ C : ℕ,
        stackComplexity (extremumStack u) ≤ queryComplexityR L u + C ∧
        queryComplexityR L u ≤ stackComplexity (extremumStack u) + C := by
  let p₁ : GridPoint 3 × GridPoint 3 := (⟨⟨3, by omega⟩⟩, ⟨⟨0, by omega⟩⟩)
  let p₂ : GridPoint 3 × GridPoint 3 := (⟨⟨2, by omega⟩⟩, ⟨⟨1, by omega⟩⟩)
  have hvalid : IsValidExtremumStack [p₁, p₂] := by
    rw [isValidExtremumStack_iff]
    refine ⟨?_, ?_, ?_⟩
    · simp [GridPoint.lt_iff_index, p₁, p₂]
    · simp [GridPoint.lt_iff_index, p₁, p₂]
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp2
      · rw [GridPoint.lt_iff_index]; exact (by omega : (0 : ℕ) < 3)
      · rw [List.mem_singleton] at hp2
        subst hp2
        rw [GridPoint.lt_iff_index]; exact (by omega : (1 : ℕ) < 2)
  have hstack : extremumStack multiLoopWitnessSeq = [p₁, p₂] :=
    extremumStack_canonGridSeq hvalid
  obtain ⟨C, hC⟩ := extremumStack_minimal_sufficient 3
  refine ⟨3, multiLoopWitnessSeq, by omega, by simp [hstack], hstack ▸ hvalid,
    fun p ↦ indicatorFunctional_isInClassR p, C, hC multiLoopWitnessSeq⟩

/-- Non-degenerate staircase-witness sequence `[1, 0, 1/3, 2/3]` on `GridSeq 3` (`L = 3 ≥ 2`),
whose strict extremum stack has depth `1` (`[(1, 0)]`) while its complete Mayergoyz staircase
stack has depth `2` (`[(1, 0), (2/3, 2/3)]`). -/
@[expose]
def staircaseWitnessSeq : GridSeq 3 :=
  ⟨[⟨⟨3, by omega⟩⟩, ⟨⟨0, by omega⟩⟩, ⟨⟨1, by omega⟩⟩, ⟨⟨2, by omega⟩⟩], by simp⟩

/-- Joint intended-domain non-vacuity witness (`L = 3 ≥ 2`) for `staircaseStack`, the
2D Preisach relay/integral family, and `staircaseStack_minimal_sufficient`. -/
theorem exists_intendedDomain_staircase_witness :
    ∃ (L : ℕ) (u : GridSeq L), 2 ≤ L ∧
      (extremumStack u).length = 1 ∧
      (staircaseStack u).length = 2 ∧
      IsValidStaircaseStack (staircaseStack u) ∧
      (∀ α β : ℚ, IsInClassRStaircase L (seqPreisachRelay (α : ℝ) (β : ℝ))) ∧
      (∀ μ : ℝ × ℝ → ℝ, IsRateIndependentStaircase (preisachIntegral (L := L) μ)) ∧
      ∃ C : ℕ,
        stackComplexity (staircaseStack u) ≤ queryComplexityRStaircase L u + C ∧
        queryComplexityRStaircase L u ≤ stackComplexity (staircaseStack u) + C := by
  let g3 : GridPoint 3 := ⟨⟨3, by omega⟩⟩
  let g0 : GridPoint 3 := ⟨⟨0, by omega⟩⟩
  let g1 : GridPoint 3 := ⟨⟨1, by omega⟩⟩
  let g2 : GridPoint 3 := ⟨⟨2, by omega⟩⟩
  have h03 : g0 < g3 := by rw [GridPoint.lt_iff_index]; exact (by omega : 0 < 3)
  have h01 : g0 < g1 := by rw [GridPoint.lt_iff_index]; exact (by omega : 0 < 1)
  have h12 : g1 < g2 := by rw [GridPoint.lt_iff_index]; exact (by omega : 1 < 2)
  have h23 : g2 < g3 := by rw [GridPoint.lt_iff_index]; exact (by omega : 2 < 3)
  have hrun : runStack staircaseWitnessSeq = ⟨[(g3, g0)], none, g2, .up⟩ := by
    have hstep1 : stackStep ⟨[], none, g3, .flat⟩ g0 = ⟨[], some g3, g0, .down⟩ := by
      rw [stackStep_def]
      simp [ne_of_lt h03, not_lt_of_gt h03]
    have hstep2 : stackStep ⟨[], some g3, g0, .down⟩ g1 = ⟨[(g3, g0)], none, g1, .up⟩ := by
      rw [stackStep_def]
      simp [ne_of_gt h01, not_lt_of_gt h01]
    have hstep3 : stackStep ⟨[(g3, g0)], none, g1, .up⟩ g2 = ⟨[(g3, g0)], none, g2, .up⟩ := by
      rw [stackStep_def]
      simp [ne_of_gt h12, h12]
    rw [runStack_def, staircaseWitnessSeq, GridSeq.head_def, GridSeq.tail_def,
      List.head_cons, List.tail_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons,
      List.foldl_nil, hstep1, hstep2, hstep3]
  have hext : extremumStack staircaseWitnessSeq = [(g3, g0)] := by
    rw [extremumStack_def, hrun, finalizeStack_def]
    simp
  have hpop : popWhileMax g2 [(g3, g0)] = [(g3, g0)] := by
    rw [popWhileMax_cons]
    simp [not_le_of_gt h23]
  have hst : staircaseStack staircaseWitnessSeq = [(g3, g0), (g2, g2)] := by
    rw [staircaseStack_def, hrun, finalizeStaircase_def]
    simp [hpop]
  obtain ⟨C, hC⟩ := staircaseStack_minimal_sufficient 3
  refine ⟨3, staircaseWitnessSeq, by omega, by simp [hext], by simp [hst],
    staircaseStack_isValid staircaseWitnessSeq,
    fun α β ↦ seqPreisachRelay_rat_isInClassRStaircase α β,
    fun μ ↦ isRateIndependentStaircase_preisachIntegral μ, C, hC staircaseWitnessSeq⟩

end DiscussionAndWitnesses

end Papers.arxiv_2605_18885

end
