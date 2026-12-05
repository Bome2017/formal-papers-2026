module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, "Locality for codes over integers",
arXiv:2604.26756 (v1), https://arxiv.org/abs/2604.26756. Original paper copyright (c) 2026 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2604_26756.Preliminaries

/-!
# Locality Definitions and Examples for Codes over the Integers

This module formalizes the locality definitions and foundational examples from Section 3 of
Giulia Cavicchioni, Eleonora Guerrini, and Julien Lavauzelle, *Locality for codes over integers*
(`arXiv:2604.26756v1`):
- helper sets `IsHelperSet` and coordinate locality `HasCoordLocality` (Definition 5);
- information sets `IsInformationSet` and minimal information sets `IsMinimalInformationSet`
  (Definition 6), together with the counterexample
  `literal_def6_contradicts_nondegenerate_and_example2` documenting the puncturing-complement
  convention;
- non-degenerate integer codes `IsNondegenerate` (Definition 7) and code locality `HasLocality`
  (Definition 8), including `HasLocality.isNondegenerate`;
- **Example 1** (`\label{ex:repetition}`, §3): the repetition code `repetitionCode q 0` for
  $2 \le q_0 < q_1 < \dots < q_{n+1}$, its cardinality $q_0$, helper-set characterization, exact
  coordinate localities $\log(q_1)/\log(q_0) > 1$ (for coordinate $0$) and
  $\log(q_0)/\log(q_i) < 1$ (for $i \ne 0$), non-degeneracy, and optimal code locality
  $r = \log(q_1)/\log(q_0)$;
- **Example 2** (§3): characterization of information sets and helper sets for Chinese Remainder
  codes `chineseRemainderCode q K` and the lower bounds
  $r \ge \log K / \log q_i \ge \log K / \log q_{\max}$ on their coordinate locality.

## Main declarations

- `Papers.arxiv_2604_26756.IsHelperSet`, `Papers.arxiv_2604_26756.HasCoordLocality`,
  `Papers.arxiv_2604_26756.IsInformationSet`,
  `Papers.arxiv_2604_26756.IsMinimalInformationSet`,
  `Papers.arxiv_2604_26756.IsNondegenerate`, `Papers.arxiv_2604_26756.HasLocality`,
  `Papers.arxiv_2604_26756.isNondegenerate_of_lt_minDist`,
  `Papers.arxiv_2604_26756.HasLocality.isNondegenerate`,
  `Papers.arxiv_2604_26756.literal_def6_contradicts_nondegenerate_and_example2`
- `Papers.arxiv_2604_26756.repetitionCode`, `Papers.arxiv_2604_26756.card_repetitionCode`,
  `Papers.arxiv_2604_26756.isHelperSet_repetitionCode_iff`,
  `Papers.arxiv_2604_26756.hasCoordLocality_zero_repetitionCode`,
  `Papers.arxiv_2604_26756.le_coordLocality_zero_repetitionCode`,
  `Papers.arxiv_2604_26756.hasCoordLocality_ne_zero_repetitionCode`,
  `Papers.arxiv_2604_26756.le_coordLocality_ne_zero_repetitionCode`,
  `Papers.arxiv_2604_26756.isNondegenerate_repetitionCode`,
  `Papers.arxiv_2604_26756.hasLocality_repetitionCode`,
  `Papers.arxiv_2604_26756.le_locality_repetitionCode`
- `Papers.arxiv_2604_26756.isInformationSet_chineseRemainderCode_iff`,
  `Papers.arxiv_2604_26756.isHelperSet_chineseRemainderCode_iff`,
  `Papers.arxiv_2604_26756.le_coordLocality_chineseRemainderCode`,
  `Papers.arxiv_2604_26756.le_coordLocality_chineseRemainderCode_max`

## Source correspondence

- §3 Definition 5 (`IsHelperSet`, `HasCoordLocality`), Definition 6 (`IsInformationSet`,
  `IsMinimalInformationSet`), Definition 7 (`IsNondegenerate`), and Definition 8 (`HasLocality`)
- §3 Example 1 (`\label{ex:repetition}`, lines 422–434): `repetitionCode`, `card_repetitionCode`,
  `isHelperSet_repetitionCode_iff`, `hasCoordLocality_zero_repetitionCode`,
  `le_coordLocality_zero_repetitionCode`, `hasCoordLocality_ne_zero_repetitionCode`,
  `le_coordLocality_ne_zero_repetitionCode`, `isNondegenerate_repetitionCode`,
  `hasLocality_repetitionCode`, `le_locality_repetitionCode`
- §3 Example 2 (lines 437–451): `isInformationSet_chineseRemainderCode_iff`,
  `isHelperSet_chineseRemainderCode_iff`, `le_coordLocality_chineseRemainderCode`,
  `le_coordLocality_chineseRemainderCode_max`

## Formalization Notes

- In §3 Definition 6 (line 407), an information set $I$ is written with
  $|\mathrm{Punct}(\mathcal{C}, I)| = |\mathcal{C}|$, whereas Definition 5 (line 385), Definition 7
  (line 412, where $[1,n] \setminus \{i\}$ is an information set), and Example 2 (line 438) use an
  information set $I$ as the retained coordinate set, corresponding to puncturing on the complement
  $[1,n] \setminus I$ (`(punctureCode Iᶜ C).card = C.card`, equivalently
  `(restrictCode I C).card = C.card`). The theorem
  `literal_def6_contradicts_nondegenerate_and_example2` witnesses this discrepancy on
  `chineseRemainderCode ![3, 4, 5] 12`.
-/

public section

open Function

namespace Papers.arxiv_2604_26756

/-! ### Section 3: Helper sets, information sets, non-degeneracy, and locality -/

/-- A coordinate subset $S \subseteq \iota \setminus \{i\}$ is a helper set for coordinate $i$ in
code `C` if $|\mathrm{Punct}(\mathcal{C}, \iota \setminus S)| =
|\mathrm{Punct}(\mathcal{C}, \iota \setminus (S \cup \{i\}))|$. -/
def IsHelperSet {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (i : ι) (S : Finset ι) : Prop :=
  i ∉ S ∧ (punctureCode Sᶜ C).card = (punctureCode (S ∪ {i})ᶜ C).card

theorem isHelperSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (i : ι) (S : Finset ι) :
    IsHelperSet C i S ↔
      i ∉ S ∧ (punctureCode Sᶜ C).card = (punctureCode (S ∪ {i})ᶜ C).card := Iff.rfl

/-- `IsHelperSet C i S` expressed in terms of the cardinalities of restricted codes on `S` and
`S ∪ {i}`. -/
theorem isHelperSet_iff_restrictCode_card {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (i : ι) (S : Finset ι) :
    IsHelperSet C i S ↔ i ∉ S ∧ (restrictCode S C).card = (restrictCode (S ∪ {i}) C).card := by
  rw [isHelperSet_def, card_punctureCode_compl_eq_card_restrictCode,
    card_punctureCode_compl_eq_card_restrictCode]

/-- `IsHelperSet C i S` holds if and only if $i \notin S$ and for any two codewords $c, c' \in C$,
agreement on $S$ implies $c_i = c'_i$. -/
theorem isHelperSet_iff_unique_recovery {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (i : ι) (S : Finset ι) :
    IsHelperSet C i S ↔ i ∉ S ∧ ∀ c ∈ C, ∀ c' ∈ C, (∀ j ∈ S, c j = c' j) → c i = c' i := by
  rw [isHelperSet_iff_restrictCode_card]
  refine and_congr_right (fun _ ↦ ?_)
  let proj : CodeSpace (fun j : (S ∪ {i} : Finset ι) ↦ q j.1) → CodeSpace (fun j : S ↦ q j.1) :=
    fun f j ↦ f ⟨j.1, Finset.mem_union_left _ j.2⟩
  have himg : restrictCode S C = (restrictCode (S ∪ {i}) C).image proj := by
    ext g
    simp only [mem_restrictCode_iff, Finset.mem_image, exists_exists_and_eq_and]
    refine exists_congr (fun c ↦ and_congr_right (fun _ ↦ ?_))
    constructor <;> intro h <;> ext ⟨j, hj⟩
    · simpa only [proj, restrict_apply] using congr_fun h ⟨j, hj⟩
    · simpa only [proj, restrict_apply] using congr_fun h ⟨j, hj⟩
  rw [himg, Finset.card_image_iff]
  constructor
  · intro hinj c hc c' hc' hS
    have hproj : proj (restrict (S ∪ {i}) c) = proj (restrict (S ∪ {i}) c') := by
      ext ⟨j, hj⟩; simp only [proj, restrict_apply]; exact hS j hj
    have heq := hinj (Finset.mem_coe.mpr (mem_restrictCode_iff.mpr ⟨c, hc, rfl⟩))
      (Finset.mem_coe.mpr (mem_restrictCode_iff.mpr ⟨c', hc', rfl⟩)) hproj
    simpa only [restrict_apply] using
      congr_fun heq ⟨i, Finset.mem_union_right _ (Finset.mem_singleton_self i)⟩
  · intro hrec u hu v hv hproj
    rcases mem_restrictCode_iff.mp (Finset.mem_coe.mp hu) with ⟨c, hc, rfl⟩
    rcases mem_restrictCode_iff.mp (Finset.mem_coe.mp hv) with ⟨c', hc', rfl⟩
    have hS : ∀ j ∈ S, c j = c' j := fun j hj ↦ by
      simpa only [proj, restrict_apply] using congr_fun hproj ⟨j, hj⟩
    have hi : c i = c' i := hrec c hc c' hc' hS
    ext ⟨j, hj⟩
    simp only [restrict_apply]
    rcases Finset.mem_union.mp hj with hjS | hji
    · exact hS j hjS
    · rw [Finset.mem_singleton.mp hji]; exact hi

/-- Coordinate `i` has locality `r > 0` in `C` if there exists a helper set `S` for `i` with
$\mathrm{wt}(S) \le q_i^r$. -/
def HasCoordLocality {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (C : Finset (CodeSpace q)) (i : ι) (r : ℝ) : Prop :=
  0 < r ∧ ∃ S : Finset ι, IsHelperSet C i S ∧ (coordWeight q S : ℝ) ≤ (q i : ℝ) ^ r

theorem hasCoordLocality_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (C : Finset (CodeSpace q)) (i : ι) (r : ℝ) :
    HasCoordLocality q C i r ↔
      0 < r ∧ ∃ S : Finset ι, IsHelperSet C i S ∧ (coordWeight q S : ℝ) ≤ (q i : ℝ) ^ r := Iff.rfl

/-- Monotonicity of coordinate locality in the locality parameter `r`. -/
theorem HasCoordLocality.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {i : ι} {r r' : ℝ}
    (hq : ∀ j, 1 ≤ q j) (h : HasCoordLocality q C i r) (hrr' : r ≤ r') :
    HasCoordLocality q C i r' := by
  rcases h with ⟨hr, S, hS, hwt⟩
  exact ⟨lt_of_lt_of_le hr hrr', S, hS,
    hwt.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq i) hrr')⟩

/-- A subset of coordinates $I \subseteq \iota$ is an information set for `C` if puncturing `C` on
the complement $I^c$ preserves the cardinality of `C`. -/
def IsInformationSet {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) : Prop := (punctureCode Iᶜ C).card = C.card

theorem isInformationSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) :
    IsInformationSet C I ↔ (punctureCode Iᶜ C).card = C.card := Iff.rfl

/-- `IsInformationSet C I` expressed in terms of the cardinality of the restriction of `C` to
`I`. -/
theorem isInformationSet_iff_restrictCode_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} (C : Finset (CodeSpace q)) (I : Finset ι) :
    IsInformationSet C I ↔ (restrictCode I C).card = C.card := by
  rw [isInformationSet_def, card_punctureCode_compl_eq_card_restrictCode]

/-- `IsInformationSet C I` holds if and only if every codeword in `C` is uniquely determined by its
coordinates in `I`. -/
theorem isInformationSet_iff_unique_recovery {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) :
    IsInformationSet C I ↔ ∀ c ∈ C, ∀ c' ∈ C, (∀ j ∈ I, c j = c' j) → c = c' := by
  rw [isInformationSet_iff_restrictCode_card, restrictCode_def, Finset.card_image_iff]
  refine ⟨fun hinj c hc c' hc' hI ↦ hinj (Finset.mem_coe.mpr hc) (Finset.mem_coe.mpr hc')
    (by ext ⟨j, hj⟩; simp only [restrict_apply]; exact hI j hj),
    fun hrec c hc c' hc' hrest ↦
      hrec c (Finset.mem_coe.mp hc) c' (Finset.mem_coe.mp hc')
        (fun j hj ↦ by simpa only [restrict_apply] using congr_fun hrest ⟨j, hj⟩)⟩

/-- Any information set `I` not containing coordinate `i` is a helper set for `i`. -/
theorem IsInformationSet.isHelperSet {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {I : Finset ι} {i : ι}
    (hI : IsInformationSet C I) (hi : i ∉ I) : IsHelperSet C i I := by
  rw [isHelperSet_iff_unique_recovery]
  exact ⟨hi, fun c hc c' hc' hagree ↦
    congr_fun ((isInformationSet_iff_unique_recovery C I).mp hI c hc c' hc' hagree) i⟩

/-- An information set `I` for `C` is minimal if no proper subset of `I` is an information set for
`C`. -/
def IsMinimalInformationSet {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) : Prop :=
  IsInformationSet C I ∧ ∀ J : Finset ι, J ⊂ I → ¬ IsInformationSet C J

theorem isMinimalInformationSet_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) (I : Finset ι) :
    IsMinimalInformationSet C I ↔
      IsInformationSet C I ∧ ∀ J : Finset ι, J ⊂ I → ¬ IsInformationSet C J := Iff.rfl

/-- An integer code `C` is non-degenerate if the complement of every single coordinate `{i}ᶜ` is an
information set for `C`. -/
def IsNondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) : Prop := ∀ i : ι, IsInformationSet C {i}ᶜ

theorem isNondegenerate_def {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    (C : Finset (CodeSpace q)) : IsNondegenerate C ↔ ∀ i : ι, IsInformationSet C {i}ᶜ := Iff.rfl

/-- In a non-degenerate integer code `C`, `{i}ᶜ` is a helper set for every coordinate `i`. -/
theorem IsNondegenerate.isHelperSet_compl_singleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)} (h : IsNondegenerate C) (i : ι) :
    IsHelperSet C i {i}ᶜ := (h i).isHelperSet (by simp)

/-- Any integer code `C` with `2 ≤ C.card` whose minimum weighted distance strictly exceeds every
coordinate modulus `q i` is non-degenerate. -/
theorem isNondegenerate_of_lt_minDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {C : Finset (CodeSpace q)}
    (hq : ∀ i, 1 ≤ q i) (hC : 2 ≤ C.card) (hmin : ∀ i, q i < minDist q C) :
    IsNondegenerate C := by
  rw [isNondegenerate_def]; intro i; rw [isInformationSet_def]
  apply card_punctureCode_eq_card_of_coordWeight_lt_minDist hq hC
  rw [compl_compl, coordWeight_singleton]; exact hmin i

/-- An integer code `C` has locality `r > 0` (is `r`-locally recoverable) if every coordinate `i`
has coordinate locality `r` in `C`. -/
def HasLocality {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (C : Finset (CodeSpace q)) (r : ℝ) : Prop := 0 < r ∧ ∀ i : ι, HasCoordLocality q C i r

theorem hasLocality_def {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → ℕ)
    (C : Finset (CodeSpace q)) (r : ℝ) :
    HasLocality q C r ↔ 0 < r ∧ ∀ i : ι, HasCoordLocality q C i r := Iff.rfl

/-- Monotonicity of code locality in the locality parameter `r`. -/
theorem HasLocality.mono {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {r r' : ℝ}
    (hq : ∀ i, 1 ≤ q i) (h : HasLocality q C r) (hrr' : r ≤ r') : HasLocality q C r' :=
  ⟨lt_of_lt_of_le h.1 hrr', fun i ↦ (h.2 i).mono hq hrr'⟩

/-- Every integer code with finite locality `r` is non-degenerate. -/
theorem HasLocality.isNondegenerate {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {C : Finset (CodeSpace q)} {r : ℝ} (h : HasLocality q C r) : IsNondegenerate C := by
  rw [isNondegenerate_def]; intro i; rw [isInformationSet_iff_unique_recovery]
  obtain ⟨_, S, hS, _⟩ := (hasCoordLocality_def _ _ _ _).mp (((hasLocality_def _ _ _).mp h).2 i)
  obtain ⟨hiS, hrec⟩ := (isHelperSet_iff_unique_recovery C i S).mp hS
  intro c hc c' hc' hagree
  ext j
  by_cases hj : j = i
  · exact hj ▸ hrec c hc c' hc' (fun k hk ↦
      hagree k (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr (fun hki ↦ hiS (hki ▸ hk)))))
  · exact hagree j (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hj))

/-- Counterexample showing that the literal Definition 6 formula
$|\mathrm{Punct}(\mathcal{C}, I)| = |\mathcal{C}|$ contradicts Definition 7 (non-degeneracy) and
Example 2 on $\mathrm{CR}((3, 4, 5), 12)$: the code is non-degenerate and
$\mathrm{wt}(\{0\}^c) = 20 \ge 12$, yet $|\mathrm{Punct}(\mathcal{C}, \{0\}^c)| \le 3 < 12$. -/
theorem literal_def6_contradicts_nondegenerate_and_example2 :
    let q := crCounterexampleModuli
    let C := chineseRemainderCode q 12
    (∀ i, 2 ≤ q i) ∧ Pairwise (Nat.Coprime on q) ∧
      C.card = 12 ∧ IsNondegenerate C ∧
      12 ≤ coordWeight q ({0}ᶜ : Finset (Fin 3)) ∧
      (punctureCode ({0}ᶜ : Finset (Fin 3)) C).card ≤ 3 ∧
      (punctureCode ({0}ᶜ : Finset (Fin 3)) C).card ≠ C.card := by
  dsimp only
  obtain ⟨hq, hcop, _, hcard, hmin, _, _⟩ :=
    exists_chineseRemainderCode_minDist_gt_amplitude_div_card
  have hq1 : ∀ i, 1 ≤ crCounterexampleModuli i :=
    fun i ↦ (by decide : 1 ≤ 2).trans (hq i)
  have : ∀ i, NeZero (crCounterexampleModuli i) :=
    fun i ↦ ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (hq i))⟩
  have hqi_lt : ∀ i : Fin 3,
      crCounterexampleModuli i < minDist crCounterexampleModuli
        (chineseRemainderCode crCounterexampleModuli 12) := by
    rw [hmin, crCounterexampleModuli_def]; intro i; fin_cases i <;> decide
  have hnondeg : IsNondegenerate (chineseRemainderCode crCounterexampleModuli 12) :=
    isNondegenerate_of_lt_minDist hq1 (by omega) hqi_lt
  have hwt : 12 ≤ coordWeight crCounterexampleModuli ({0}ᶜ : Finset (Fin 3)) := by
    rw [coordWeight_def, crCounterexampleModuli_def]; decide
  have hpunct_le :
      (punctureCode ({0}ᶜ : Finset (Fin 3))
        (chineseRemainderCode crCounterexampleModuli 12)).card ≤ 3 := by
    have hle := card_punctureCode_le_coordWeight_compl ({0}ᶜ : Finset (Fin 3))
      (chineseRemainderCode crCounterexampleModuli 12)
    rw [compl_compl, coordWeight_singleton] at hle
    exact hle.trans_eq (by rw [crCounterexampleModuli_def]; rfl)
  exact ⟨hq, hcop, hcard, hnondeg, hwt, hpunct_le, by omega⟩

/-! ### Internal logarithmic helper lemmas -/

private theorem rpow_log_div_log {a b : ℝ} (ha : 1 < a) (hb : 0 < b) :
    a ^ (Real.log b / Real.log a) = b := by
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  rw [Real.rpow_def_of_pos ha0, mul_div_cancel₀ _ (ne_of_gt (Real.log_pos ha)), Real.exp_log hb]

private theorem log_div_log_le_of_le_rpow {a b r : ℝ} (ha : 1 < a) (hb : 0 < b)
    (h : b ≤ a ^ r) : Real.log b / Real.log a ≤ r := by
  rw [div_le_iff₀ (Real.log_pos ha)]
  exact (Real.log_le_log hb h).trans_eq (Real.log_rpow (lt_trans zero_lt_one ha) r)

/-! ### Section 3 Example 1: The repetition integer code -/

/-- The repetition integer code $\mathrm{CR}(q, q_{i_0}) = \{\phi(x) \mid 0 \le x < q_{i_0}\}$. -/
def repetitionCode {n : ℕ} (q : Fin n → ℕ) (i₀ : Fin n) : Finset (CodeSpace q) :=
  chineseRemainderCode q (q i₀)

theorem repetitionCode_def {n : ℕ} (q : Fin n → ℕ) (i₀ : Fin n) :
    repetitionCode q i₀ = chineseRemainderCode q (q i₀) := by rfl

private theorem val_residueMap_eq_of_lt_q_zero {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {x : ℕ} (hx : x < q 0) (j : Fin (n + 2)) :
    (residueMap q x j).val = x := by
  have hq0j : q 0 ≤ q j := hmono.monotone (Fin.zero_le j)
  have : NeZero (q j) := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (hq.trans hq0j))⟩
  rw [residueMap_apply]
  exact ZMod.val_natCast_of_lt (lt_of_lt_of_le hx hq0j)

private theorem eq_of_mem_repetitionCode_of_apply_eq {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {c c' : CodeSpace q}
    (hc : c ∈ repetitionCode q 0) (hc' : c' ∈ repetitionCode q 0)
    {j : Fin (n + 2)} (hj : c j = c' j) : c = c' := by
  rw [repetitionCode_def] at hc hc'
  rcases mem_chineseRemainderCode_iff.mp hc with ⟨x, hx, rfl⟩
  rcases mem_chineseRemainderCode_iff.mp hc' with ⟨y, hy, rfl⟩
  have hval : (residueMap q x j).val = (residueMap q y j).val := congrArg ZMod.val hj
  rw [val_residueMap_eq_of_lt_q_zero hq hmono hx j,
    val_residueMap_eq_of_lt_q_zero hq hmono hy j] at hval
  exact congrArg (residueMap q) hval

/-- When $2 \le q_0 < q_1 < \dots < q_{n+1}$, the repetition code `repetitionCode q 0` has
cardinality $q_0$. -/
theorem card_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ} (hq : 2 ≤ q 0) (hmono : StrictMono q) :
    (repetitionCode q 0).card = q 0 := by
  rw [repetitionCode_def, chineseRemainderCode_def, Finset.card_image_of_injOn, Finset.card_range]
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_range] at hx hy
  have h0 := congrArg (fun c : CodeSpace q ↦ (c 0).val) hxy
  rwa [val_residueMap_eq_of_lt_q_zero hq hmono hx 0,
    val_residueMap_eq_of_lt_q_zero hq hmono hy 0] at h0

/-- In the repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli,
any nonempty subset $S \subseteq \mathrm{univ} \setminus \{i\}$ is a helper set for $i$. -/
theorem isHelperSet_repetitionCode_of_nonempty {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {i : Fin (n + 2)} {S : Finset (Fin (n + 2))}
    (hi : i ∉ S) (hS : S.Nonempty) : IsHelperSet (repetitionCode q 0) i S := by
  rw [isHelperSet_iff_unique_recovery]
  rcases hS with ⟨j, hj⟩
  exact ⟨hi, fun c hc c' hc' hagree ↦
    congr_fun (eq_of_mem_repetitionCode_of_apply_eq hq hmono hc hc' (hagree j hj)) i⟩

/-- In the repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli,
any singleton $\{j\}$ with $j \ne i$ is a helper set for coordinate $i$. -/
theorem isHelperSet_singleton_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {i j : Fin (n + 2)} (hij : i ≠ j) :
    IsHelperSet (repetitionCode q 0) i {j} :=
  isHelperSet_repetitionCode_of_nonempty hq hmono (Finset.notMem_singleton.mpr hij)
    (Finset.singleton_nonempty j)

/-- In the repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli,
the empty set $\emptyset$ is not a helper set for any coordinate $i$. -/
theorem not_isHelperSet_empty_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) (i : Fin (n + 2)) :
    ¬ IsHelperSet (repetitionCode q 0) i ∅ := by
  rw [isHelperSet_iff_unique_recovery]
  rintro ⟨_, hrec⟩
  have h0 : residueMap q 0 ∈ repetitionCode q 0 := by
    rw [repetitionCode_def]; exact mem_chineseRemainderCode_iff.mpr ⟨0, by omega, rfl⟩
  have h1 : residueMap q 1 ∈ repetitionCode q 0 := by
    rw [repetitionCode_def]; exact mem_chineseRemainderCode_iff.mpr ⟨1, by omega, rfl⟩
  have hval := congrArg ZMod.val (hrec _ h0 _ h1 (fun _ hj ↦ (Finset.notMem_empty _ hj).elim))
  rw [val_residueMap_eq_of_lt_q_zero hq hmono (by omega : 0 < q 0) i,
    val_residueMap_eq_of_lt_q_zero hq hmono (by omega : 1 < q 0) i] at hval
  omega

/-- Exact characterization of helper sets in the repetition code `repetitionCode q 0`: a subset $S$
is a helper set for coordinate $i$ if and only if $i \notin S$ and $S$ is nonempty. -/
theorem isHelperSet_repetitionCode_iff {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) (i : Fin (n + 2)) (S : Finset (Fin (n + 2))) :
    IsHelperSet (repetitionCode q 0) i S ↔ i ∉ S ∧ S.Nonempty := by
  refine ⟨fun h ↦ ⟨((isHelperSet_def _ _ _).mp h).1, ?_⟩,
    fun ⟨hi, hne⟩ ↦ isHelperSet_repetitionCode_of_nonempty hq hmono hi hne⟩
  rw [Finset.nonempty_iff_ne_empty]; rintro rfl
  exact not_isHelperSet_empty_repetitionCode hq hmono i h

/-- For $2 \le q_0 < q_1 < \dots < q_{n+1}$, the locality ratio $\log(q_1) / \log(q_0)$ of
coordinate $0$ in the repetition code is strictly greater than $1$. -/
theorem one_lt_log_div_log_zero_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) : 1 < Real.log (q 1 : ℝ) / Real.log (q 0 : ℝ) := by
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  rw [one_lt_div (Real.log_pos hq0_gt1)]
  exact Real.log_lt_log (lt_trans zero_lt_one hq0_gt1) (by exact_mod_cast hmono Fin.zero_lt_one)

/-- In the repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli,
coordinate $0$ has locality $\log(q_1) / \log(q_0)$ via the helper set $\{1\}$. -/
theorem hasCoordLocality_zero_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) :
    HasCoordLocality q (repetitionCode q 0) 0 (Real.log (q 1 : ℝ) / Real.log (q 0 : ℝ)) := by
  rw [hasCoordLocality_def]
  refine ⟨lt_trans zero_lt_one (one_lt_log_div_log_zero_repetitionCode hq hmono), {1},
    isHelperSet_singleton_repetitionCode hq hmono (ne_of_lt Fin.zero_lt_one), ?_⟩
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hq1_pos : (0 : ℝ) < (q 1 : ℝ) := by
    have := hmono Fin.zero_lt_one; exact_mod_cast (by omega : 0 < q 1)
  rw [coordWeight_singleton, rpow_log_div_log hq0_gt1 hq1_pos]

/-- Optimality of the locality of coordinate $0$ in the repetition code: any locality $r$ of
coordinate $0$ in `repetitionCode q 0` satisfies $\log(q_1) / \log(q_0) \le r$. -/
theorem le_coordLocality_zero_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {r : ℝ}
    (hr : HasCoordLocality q (repetitionCode q 0) 0 r) :
    Real.log (q 1 : ℝ) / Real.log (q 0 : ℝ) ≤ r := by
  rcases (hasCoordLocality_def _ _ _ _).mp hr with ⟨_, S, hS, hwt⟩
  obtain ⟨h0S, ⟨j, hjS⟩⟩ := (isHelperSet_repetitionCode_iff hq hmono 0 S).mp hS
  have hj0 : j ≠ 0 := fun h ↦ h0S (h ▸ hjS)
  have h1j : (1 : Fin (n + 2)) ≤ j := by
    rw [Fin.le_iff_val_le_val, Fin.val_one]
    have : j.val ≠ 0 := fun h ↦ hj0 (Fin.ext h); omega
  have hq_ge1 : ∀ k : Fin (n + 2), 1 ≤ q k := fun k ↦ by
    have := hmono.monotone (Fin.zero_le k); omega
  have hq1_le_wt : q 1 ≤ coordWeight q S :=
    (hmono.monotone h1j).trans (by
      simpa [coordWeight_singleton] using
        coordWeight_mono hq_ge1 (Finset.singleton_subset_iff.mpr hjS))
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hq1_pos : (0 : ℝ) < (q 1 : ℝ) := by
    have := hmono Fin.zero_lt_one; exact_mod_cast (by omega : 0 < q 1)
  exact log_div_log_le_of_le_rpow hq0_gt1 hq1_pos
    ((by exact_mod_cast hq1_le_wt : (q 1 : ℝ) ≤ (coordWeight q S : ℝ)).trans hwt)

/-- For $2 \le q_0 < q_1 < \dots < q_{n+1}$ and any coordinate $i \ne 0$, the locality ratio
$\log(q_0) / \log(q_i)$ is strictly in $(0, 1)$. -/
theorem log_div_log_lt_one_ne_zero_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {i : Fin (n + 2)} (hi : i ≠ 0) :
    0 < Real.log (q 0 : ℝ) / Real.log (q i : ℝ) ∧
      Real.log (q 0 : ℝ) / Real.log (q i : ℝ) < 1 := by
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hq0i : (q 0 : ℝ) < (q i : ℝ) := by exact_mod_cast hmono (Fin.pos_iff_ne_zero.mpr hi)
  have hlogi : 0 < Real.log (q i : ℝ) := Real.log_pos (lt_trans hq0_gt1 hq0i)
  exact ⟨div_pos (Real.log_pos hq0_gt1) hlogi,
    (div_lt_one hlogi).mpr (Real.log_lt_log (lt_trans zero_lt_one hq0_gt1) hq0i)⟩

/-- In the repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli,
every coordinate $i \ne 0$ has locality $\log(q_0) / \log(q_i)$ via $\{0\}$. -/
theorem hasCoordLocality_ne_zero_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {i : Fin (n + 2)} (hi : i ≠ 0) :
    HasCoordLocality q (repetitionCode q 0) i (Real.log (q 0 : ℝ) / Real.log (q i : ℝ)) := by
  rw [hasCoordLocality_def]
  refine ⟨(log_div_log_lt_one_ne_zero_repetitionCode hq hmono hi).1, {0},
    isHelperSet_singleton_repetitionCode hq hmono hi, ?_⟩
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hqi_gt1 : (1 : ℝ) < (q i : ℝ) :=
    lt_trans hq0_gt1 (by exact_mod_cast hmono (Fin.pos_iff_ne_zero.mpr hi))
  rw [coordWeight_singleton, rpow_log_div_log hqi_gt1 (lt_trans zero_lt_one hq0_gt1)]

/-- Optimality of the locality of every coordinate $i \ne 0$ in the repetition code: any locality
$r$ of coordinate $i$ in `repetitionCode q 0` satisfies $\log(q_0) / \log(q_i) \le r$. -/
theorem le_coordLocality_ne_zero_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {i : Fin (n + 2)} (hi : i ≠ 0) {r : ℝ}
    (hr : HasCoordLocality q (repetitionCode q 0) i r) :
    Real.log (q 0 : ℝ) / Real.log (q i : ℝ) ≤ r := by
  rcases (hasCoordLocality_def _ _ _ _).mp hr with ⟨_, S, hS, hwt⟩
  obtain ⟨_, ⟨j, hjS⟩⟩ := (isHelperSet_repetitionCode_iff hq hmono i S).mp hS
  have hq_ge1 : ∀ k : Fin (n + 2), 1 ≤ q k := fun k ↦ by
    have := hmono.monotone (Fin.zero_le k); omega
  have hq0_le_wt : q 0 ≤ coordWeight q S :=
    (hmono.monotone (Fin.zero_le j)).trans (by
      simpa [coordWeight_singleton] using
        coordWeight_mono hq_ge1 (Finset.singleton_subset_iff.mpr hjS))
  have hq0_gt1 : (1 : ℝ) < (q 0 : ℝ) := by exact_mod_cast (by omega : 1 < q 0)
  have hqi_gt1 : (1 : ℝ) < (q i : ℝ) :=
    lt_trans hq0_gt1 (by exact_mod_cast hmono (Fin.pos_iff_ne_zero.mpr hi))
  exact log_div_log_le_of_le_rpow hqi_gt1 (lt_trans zero_lt_one hq0_gt1)
    ((by exact_mod_cast hq0_le_wt : (q 0 : ℝ) ≤ (coordWeight q S : ℝ)).trans hwt)

/-- The repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli is
non-degenerate. -/
theorem isNondegenerate_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) : IsNondegenerate (repetitionCode q 0) := by
  rw [isNondegenerate_def]; intro i; rw [isInformationSet_iff_unique_recovery]
  intro c hc c' hc' hagree
  let j : Fin (n + 2) := if i = 0 then 1 else 0
  have hji : j ≠ i := by
    dsimp only [j]; split_ifs with h
    · exact h ▸ ne_of_gt Fin.zero_lt_one
    · exact Ne.symm h
  exact eq_of_mem_repetitionCode_of_apply_eq hq hmono hc hc'
    (hagree j (Finset.mem_compl.mpr (Finset.notMem_singleton.mpr hji)))

/-- The repetition code `repetitionCode q 0` with $2 \le q_0$ and strictly increasing moduli has
code locality $r = \log(q_1) / \log(q_0)$. -/
theorem hasLocality_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) :
    HasLocality q (repetitionCode q 0) (Real.log (q 1 : ℝ) / Real.log (q 0 : ℝ)) := by
  rw [hasLocality_def]
  have hr1 := one_lt_log_div_log_zero_repetitionCode hq hmono
  have hq_ge1 : ∀ k : Fin (n + 2), 1 ≤ q k := fun k ↦ by
    have := hmono.monotone (Fin.zero_le k); omega
  refine ⟨lt_trans zero_lt_one hr1, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · exact hi ▸ hasCoordLocality_zero_repetitionCode hq hmono
  · exact (hasCoordLocality_ne_zero_repetitionCode hq hmono hi).mono hq_ge1
      (le_of_lt (lt_trans (log_div_log_lt_one_ne_zero_repetitionCode hq hmono hi).2 hr1))

/-- Optimality of the code locality of the repetition code: any code locality $r$ of
`repetitionCode q 0` satisfies $\log(q_1) / \log(q_0) \le r$. -/
theorem le_locality_repetitionCode {n : ℕ} {q : Fin (n + 2) → ℕ}
    (hq : 2 ≤ q 0) (hmono : StrictMono q) {r : ℝ}
    (hr : HasLocality q (repetitionCode q 0) r) :
    Real.log (q 1 : ℝ) / Real.log (q 0 : ℝ) ≤ r :=
  le_coordLocality_zero_repetitionCode hq hmono (((hasLocality_def _ _ _).mp hr).2 0)

/-! ### Section 3 Example 2: Information sets and locality of Chinese Remainder codes -/

/-- By the Chinese Remainder Theorem, any coordinate subset $T \subseteq \iota$ with
$K \le \mathrm{wt}(T)$ is an information set for `chineseRemainderCode q K`. -/
theorem isInformationSet_chineseRemainderCode_of_le_coordWeight {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} {K : ℕ} {T : Finset ι}
    (hcop : Pairwise (Nat.Coprime on q)) (hK : K ≤ coordWeight q T) :
    IsInformationSet (chineseRemainderCode q K) T := by
  rw [isInformationSet_iff_unique_recovery]; intro c hc c' hc' hagree
  rcases mem_chineseRemainderCode_iff.mp hc with ⟨x, hx, rfl⟩
  rcases mem_chineseRemainderCode_iff.mp hc' with ⟨y, hy, rfl⟩
  have hmod := (residueMap_eq_on_iff_mod_eq (hcop.set_pairwise _)).mp hagree
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le hx hK), Nat.mod_eq_of_lt (lt_of_lt_of_le hy hK)] at hmod
  exact congrArg (residueMap q) hmod

/-- Characterization of information sets for a Chinese Remainder code `chineseRemainderCode q K`
with pairwise coprime moduli and $K \le N$: a subset $T \subseteq \iota$ is an information set if
and only if $K \le \mathrm{wt}(T)$. -/
theorem isInformationSet_chineseRemainderCode_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {K : ℕ} {T : Finset ι}
    (hq : ∀ i, 2 ≤ q i) (hcop : Pairwise (Nat.Coprime on q)) (hKN : K ≤ amplitude q) :
    IsInformationSet (chineseRemainderCode q K) T ↔ K ≤ coordWeight q T := by
  refine ⟨fun hT ↦ ?_, isInformationSet_chineseRemainderCode_of_le_coordWeight hcop⟩
  have : ∀ i, NeZero (q i) := fun i ↦ ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) (hq i))⟩
  rw [isInformationSet_iff_restrictCode_card, card_chineseRemainderCode hcop hKN] at hT
  exact hT ▸ card_restrictCode_le_coordWeight T (chineseRemainderCode q K)

/-- In a Chinese Remainder code `chineseRemainderCode q K` with pairwise coprime moduli $q_j \ge 2$,
no subset $S \subseteq \iota$ of weight $\mathrm{wt}(S) < K$ is a helper set for any $i$. -/
theorem not_isHelperSet_chineseRemainderCode_of_coordWeight_lt {ι : Type*} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} {K : ℕ} {i : ι} {S : Finset ι}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q)) (hwt : coordWeight q S < K) :
    ¬ IsHelperSet (chineseRemainderCode q K) i S := by
  rw [isHelperSet_iff_unique_recovery]; rintro ⟨hiS, hrec⟩
  have hW_pos := coordWeight_pos (fun j ↦ lt_of_lt_of_le (by decide : 0 < 2) (hq j)) S
  have h0_mem : residueMap q 0 ∈ chineseRemainderCode q K :=
    mem_chineseRemainderCode_iff.mpr ⟨0, lt_trans hW_pos hwt, rfl⟩
  have hW_mem : residueMap q (coordWeight q S) ∈ chineseRemainderCode q K :=
    mem_chineseRemainderCode_iff.mpr ⟨coordWeight q S, hwt, rfl⟩
  have hagree : ∀ j ∈ S, residueMap q (coordWeight q S) j = residueMap q 0 j := fun j hj ↦ by
    rw [residueMap_apply, residueMap_apply, Nat.cast_zero, ZMod.natCast_eq_zero_iff,
      coordWeight_def]
    exact Finset.dvd_prod_of_mem q hj
  have heq := hrec _ hW_mem _ h0_mem hagree
  rw [residueMap_apply, residueMap_apply, Nat.cast_zero, ZMod.natCast_eq_zero_iff] at heq
  have hcop_iS : Nat.Coprime (q i) (coordWeight q S) :=
    coprime_coordWeight_of_forall (fun j hj ↦ hcop (fun h ↦ hiS (h ▸ hj)))
  have hle1 := Nat.le_of_dvd zero_lt_one (hcop_iS.dvd_of_dvd_mul_right (by simpa using heq))
  have hge2 := hq i; omega

/-- Exact characterization of helper sets in a Chinese Remainder code `chineseRemainderCode q K`
with pairwise coprime moduli $q_j \ge 2$: a subset $S$ is a helper set for coordinate $i$ if and
only if $i \notin S$ and $K \le \mathrm{wt}(S)$. -/
theorem isHelperSet_chineseRemainderCode_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {K : ℕ} {i : ι} {S : Finset ι}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q)) :
    IsHelperSet (chineseRemainderCode q K) i S ↔ i ∉ S ∧ K ≤ coordWeight q S := by
  refine ⟨fun hS ↦ ⟨((isHelperSet_def _ _ _).mp hS).1, ?_⟩, fun ⟨hiS, hK⟩ ↦
    (isInformationSet_chineseRemainderCode_of_le_coordWeight hcop hK).isHelperSet hiS⟩
  by_contra hlt
  exact not_isHelperSet_chineseRemainderCode_of_coordWeight_lt hq hcop (Nat.lt_of_not_le hlt) hS

/-- Lower bound on the locality of coordinate $i$ in the Chinese Remainder code
`chineseRemainderCode q K`: any locality $r$ of coordinate $i$ satisfies
$\log K / \log q_i \le r$. -/
theorem le_coordLocality_chineseRemainderCode {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ι → ℕ} {K : ℕ} {i : ι} {r : ℝ}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q)) (hK : 1 ≤ K)
    (hr : HasCoordLocality q (chineseRemainderCode q K) i r) :
    Real.log (K : ℝ) / Real.log (q i : ℝ) ≤ r := by
  rcases (hasCoordLocality_def _ _ _ _).mp hr with ⟨_, S, hS, hwt⟩
  have hK_le : K ≤ coordWeight q S := ((isHelperSet_chineseRemainderCode_iff hq hcop).mp hS).2
  have hqi_gt1 : (1 : ℝ) < (q i : ℝ) := by have := hq i; exact_mod_cast (by omega : 1 < q i)
  exact log_div_log_le_of_le_rpow hqi_gt1 (by exact_mod_cast (by omega : 0 < K))
    ((by exact_mod_cast hK_le : (K : ℝ) ≤ (coordWeight q S : ℝ)).trans hwt)

/-- Lower bound on the locality of any coordinate $i$ in the Chinese Remainder code
`chineseRemainderCode q K` in terms of $q_{\max} = \max_j q_j$: $\log K / \log q_{\max} \le r$. -/
theorem le_coordLocality_chineseRemainderCode_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {q : ι → ℕ} {K : ℕ} {i : ι} {r : ℝ}
    (hq : ∀ j, 2 ≤ q j) (hcop : Pairwise (Nat.Coprime on q)) (hK : 1 ≤ K)
    (hr : HasCoordLocality q (chineseRemainderCode q K) i r) :
    Real.log (K : ℝ) / Real.log ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) ≤ r := by
  have hle_i := le_coordLocality_chineseRemainderCode hq hcop hK hr
  have hqi_gt1 : (1 : ℝ) < (q i : ℝ) := by have := hq i; exact_mod_cast (by omega : 1 < q i)
  have hqi_le_max : (q i : ℝ) ≤ ((Finset.univ.sup' Finset.univ_nonempty q : ℕ) : ℝ) := by
    exact_mod_cast Finset.le_sup' q (Finset.mem_univ i)
  have hlog_le := Real.log_le_log (lt_trans zero_lt_one hqi_gt1) hqi_le_max
  exact (div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast hK))
    (Real.log_pos hqi_gt1) hlog_le).trans hle_i

/-- Non-vacuity witness for `IsMinimalInformationSet`: in the Chinese Remainder code
$\mathrm{CR}((3, 4, 5), 12)$, $\{0, 1\}$ (of weight $12$) is a minimal information set. -/
theorem isMinimalInformationSet_chineseRemainderCode_witness :
    IsMinimalInformationSet (chineseRemainderCode crCounterexampleModuli 12)
      ({0, 1} : Finset (Fin 3)) := by
  obtain ⟨hq, hcop, hamp, _, _, _, _⟩ :=
    exists_chineseRemainderCode_minDist_gt_amplitude_div_card
  rw [isMinimalInformationSet_def]
  refine ⟨isInformationSet_chineseRemainderCode_of_le_coordWeight hcop
    (by rw [coordWeight_def, crCounterexampleModuli_def]; decide), fun J hJ hinfo ↦ ?_⟩
  have hle := (isInformationSet_chineseRemainderCode_iff hq hcop (by rw [hamp]; decide)).mp hinfo
  rw [coordWeight_def, crCounterexampleModuli_def] at hle
  have hdec : ∀ A : Finset (Fin 3),
      A ⊂ ({0, 1} : Finset (Fin 3)) → ¬ 12 ≤ ∏ i ∈ A, (![3, 4, 5] : Fin 3 → ℕ) i := by
    decide
  exact hdec J hJ hle

end Papers.arxiv_2604_26756
