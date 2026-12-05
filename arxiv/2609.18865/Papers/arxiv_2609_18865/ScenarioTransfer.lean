module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minbo Gao, Zhengfeng Ji, Chenghua Liu,
   "Quantum Behaviors Are Not Semialgebraic", arXiv:2609.18865 (v1),
   https://arxiv.org/abs/2609.18865. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_18865.Models


/-!
# Linear Scenario Embeddings and Restrictions

Linear embedding $E : \mathbb{R}^{4 \times 4 \times 2 \times 2} \to
\mathbb{R}^{n_A \times n_B \times m_A \times m_B}$ and left-inverse restriction $R$ for arbitrary
larger Bell scenarios $n_A, n_B \ge 4$ and $m_A, m_B \ge 2$ (
and the $n \ge 4$ side of ).

## Main declarations

* `Papers.arxiv_2609_18865.embedBehavior`, `Papers.arxiv_2609_18865.restrictBehavior`,
  `Papers.arxiv_2609_18865.restrictBehavior_embedBehavior`:
  linear scenario embedding (duplicating input `0` and padding unused outcomes with `0`) and its
  left inverse (restricting to the first four inputs and merging extra outcomes into `0`).
* `Papers.arxiv_2609_18865.embedBehavior_mem_finiteTensorCorrelations_iff`,
  `Papers.arxiv_2609_18865.embedBehavior_mem_approxTensorCorrelations_iff`,
  `Papers.arxiv_2609_18865.embedBehavior_mem_commutingOperatorCorrelations_iff`,
  `Papers.arxiv_2609_18865.embedBehavior_mem_mixedPOVMCorrelations_iff`,
  `Papers.arxiv_2609_18865.isSynchronous_embedBehavior`:
  preservation and reflection of $C_q$, $C_{qa}$, $C_{qc}$, `MixedPOVMCorrelations`, and synchrony
  under `embedBehavior`.

## Source correspondence

* `prl-Nonsemialgebraicity.tex`,  and
  .

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open CStarAlgebra Set

namespace Papers.arxiv_2609_18865

section ScenarioTransfer

variable {nA nB mA mB : ℕ}

private def truncInput {n : ℕ} (i : Fin n) : Input4 :=
  if hi : i.1 < 4 then ⟨i.1, hi⟩ else 0

private def truncOutput {m : ℕ} (a : Fin m) : Output2 :=
  if ha : a.1 < 2 then ⟨a.1, ha⟩ else 0

private lemma truncInput_cast {n : ℕ} (hn : 4 ≤ n) (i : Input4) :
    truncInput (⟨i.1, lt_of_lt_of_le i.2 hn⟩ : Fin n) = i := by
  dsimp [truncInput]
  simp [i.2]

private lemma truncOutput_cast {m : ℕ} (hm : 2 ≤ m) (a : Output2) :
    truncOutput (⟨a.1, lt_of_lt_of_le a.2 hm⟩ : Fin m) = a := by
  dsimp [truncOutput]
  simp [a.2]

private lemma truncOutput_eq_of_lt {m : ℕ} {a : Fin m} (ha : a.1 < 2) :
    truncOutput a = ⟨a.1, ha⟩ := by
  dsimp [truncOutput]
  simp [ha]

/-- Linear scenario embedding $E : \mathbb{R}^{4 \times 4 \times 2 \times 2} \to
\mathbb{R}^{n_A \times n_B \times m_A \times m_B}$ (for $n_A, n_B \ge 4$ and $m_A, m_B \ge 2$)
duplicating measurement `0` for added inputs and assigning `0` probability to added outcomes. -/
def embedBehavior (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB) :=
  fun i j a b ↦
    if ha : a.1 < 2 then
      if hb : b.1 < 2 then
        p (if hi : i.1 < 4 then ⟨i.1, hi⟩ else 0)
          (if hj : j.1 < 4 then ⟨j.1, hj⟩ else 0)
          ⟨a.1, ha⟩ ⟨b.1, hb⟩
      else 0
    else 0

/-- Definitional formula for `embedBehavior`. -/
theorem embedBehavior_def (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p =
      fun i j a b ↦
        if ha : a.1 < 2 then
          if hb : b.1 < 2 then
            p (if hi : i.1 < 4 then ⟨i.1, hi⟩ else 0)
              (if hj : j.1 < 4 then ⟨j.1, hj⟩ else 0)
              ⟨a.1, ha⟩ ⟨b.1, hb⟩
          else 0
        else 0 := by rfl

/-- Entrywise evaluation of `embedBehavior`. -/
@[simp, grind =]
theorem embedBehavior_apply (p : BipartiteCorrelation Input4 Input4 Output2 Output2)
    (i : Fin nA) (j : Fin nB) (a : Fin mA) (b : Fin mB) :
    embedBehavior p i j a b =
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then
          p (if hi : i.1 < 4 then ⟨i.1, hi⟩ else 0)
            (if hj : j.1 < 4 then ⟨j.1, hj⟩ else 0)
            ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else 0
      else 0 := by rfl

/-- Linear scenario restriction $R : \mathbb{R}^{n_A \times n_B \times m_A \times m_B} \to
\mathbb{R}^{4 \times 4 \times 2 \times 2}$ restricting to the first four inputs and merging all
outcomes `≥ 2` with outcome `0`. -/
def restrictBehavior (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (q : BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :
    BipartiteCorrelation Input4 Input4 Output2 Output2 :=
  fun i j a b ↦
    ∑ a' : Fin mA, ∑ b' : Fin mB,
      if (if ha' : a'.1 < 2 then (⟨a'.1, ha'⟩ : Output2) else 0) = a ∧
         (if hb' : b'.1 < 2 then (⟨b'.1, hb'⟩ : Output2) else 0) = b then
        q ⟨i.1, lt_of_lt_of_le i.2 hnA⟩ ⟨j.1, lt_of_lt_of_le j.2 hnB⟩ a' b'
      else 0

/-- Entrywise evaluation of `restrictBehavior`. -/
@[simp, grind =]
theorem restrictBehavior_apply (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (q : BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB))
    (i j : Input4) (a b : Output2) :
    restrictBehavior hnA hnB q i j a b =
      ∑ a' : Fin mA, ∑ b' : Fin mB,
        if (if ha' : a'.1 < 2 then (⟨a'.1, ha'⟩ : Output2) else 0) = a ∧
           (if hb' : b'.1 < 2 then (⟨b'.1, hb'⟩ : Output2) else 0) = b then
          q ⟨i.1, lt_of_lt_of_le i.2 hnA⟩ ⟨j.1, lt_of_lt_of_le j.2 hnB⟩ a' b'
        else 0 := by rfl

private lemma embedBehavior_eq_trunc (p : BipartiteCorrelation Input4 Input4 Output2 Output2)
    (i : Fin nA) (j : Fin nB) (a : Fin mA) (b : Fin mB) :
    embedBehavior p i j a b =
      if ha : a.1 < 2 then
        if hb : b.1 < 2 then
          p (truncInput i) (truncInput j) ⟨a.1, ha⟩ ⟨b.1, hb⟩
        else 0
      else 0 := rfl

private lemma restrictBehavior_eq_trunc (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (q : BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB))
    (i j : Input4) (a b : Output2) :
    restrictBehavior hnA hnB q i j a b =
      ∑ a' : Fin mA, ∑ b' : Fin mB,
        if truncOutput a' = a ∧ truncOutput b' = b then
          q ⟨i.1, lt_of_lt_of_le i.2 hnA⟩ ⟨j.1, lt_of_lt_of_le j.2 hnB⟩ a' b'
        else 0 := rfl

/-- Left-inverse identity $R(E(p)) = p$. -/
theorem restrictBehavior_embedBehavior (hnA : 4 ≤ nA) (hnB : 4 ≤ nB) (hmA : 2 ≤ mA)
    (hmB : 2 ≤ mB) (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    restrictBehavior hnA hnB (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p) =
      p := by
  ext i j a b
  rw [restrictBehavior_eq_trunc]
  let a₀ : Fin mA := ⟨a.1, lt_of_lt_of_le a.2 hmA⟩
  let b₀ : Fin mB := ⟨b.1, lt_of_lt_of_le b.2 hmB⟩
  rw [Finset.sum_eq_single a₀]
  · rw [Finset.sum_eq_single b₀]
    · rw [truncOutput_cast hmA a, truncOutput_cast hmB b, embedBehavior_eq_trunc]
      simp [a₀, b₀, a.2, b.2, truncInput_cast hnA i, truncInput_cast hnB j]
    · intro b' _ hb'
      rw [embedBehavior_eq_trunc]
      by_cases hltA : a₀.1 < 2
      · by_cases hltB : b'.1 < 2
        · simp only [hltA, hltB, ↓reduceDIte]
          rw [truncOutput_eq_of_lt hltB]
          split_ifs with hcond
          · exfalso
            apply hb'
            apply Fin.ext
            simpa [b₀] using congrArg (fun x : Output2 ↦ x.1) hcond.2
          · rfl
        · simp [hltA, hltB]
      · simp [hltA]
    · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [embedBehavior_eq_trunc]
    by_cases hltA : a'.1 < 2
    · simp only [hltA, ↓reduceDIte]
      rw [truncOutput_eq_of_lt hltA]
      split_ifs with hcond
      · exfalso
        apply ha'
        apply Fin.ext
        simpa [a₀] using congrArg (fun x : Output2 ↦ x.1) hcond.1
      · rfl
      · rfl
    · simp [hltA]
  · simp

private lemma continuous_eval_entry {X Y A B : Type*} (x : X) (y : Y) (a : A) (b : B) :
    Continuous (fun p : BipartiteCorrelation X Y A B ↦ p x y a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp
    ((continuous_apply y).comp (continuous_apply x)))

private lemma continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- `restrictBehavior` is continuous. -/
theorem continuous_restrictBehavior (hnA : 4 ≤ nA) (hnB : 4 ≤ nB) :
    Continuous (restrictBehavior (mA := mA) (mB := mB) hnA hnB) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp_rw [restrictBehavior_eq_trunc]
  refine continuous_finset_sum_real Finset.univ fun a' _ ↦
    continuous_finset_sum_real Finset.univ fun b' _ ↦ ?_
  by_cases h1 : truncOutput a' = a <;> by_cases h2 : truncOutput b' = b <;>
    simp only [h1, h2, and_self, and_false, false_and, ↓reduceIte]
  · exact continuous_eval_entry _ _ _ _
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

/-- `embedBehavior` is continuous. -/
theorem continuous_embedBehavior :
    Continuous (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB)) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
  simp_rw [embedBehavior_eq_trunc]
  by_cases ha : a.1 < 2
  · by_cases hb : b.1 < 2
    · simp only [ha, hb, ↓reduceDIte]
      exact continuous_eval_entry _ _ _ _
    · simp only [ha, hb, ↓reduceDIte]
      exact continuous_const
  · simp only [ha, ↓reduceDIte]
    exact continuous_const

private def embedPVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (E : Input4 → Output2 → H →L[ℂ] H) (i : Fin n) (a : Fin m) : H →L[ℂ] H :=
  if ha : a.1 < 2 then E (truncInput i) ⟨a.1, ha⟩ else 0

private def restrictPVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n m : ℕ} (hn : 4 ≤ n) (E : Fin n → Fin m → H →L[ℂ] H) (i : Input4) (a : Output2) :
    H →L[ℂ] H :=
  ∑ a' : Fin m, if truncOutput a' = a then E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a' else 0

private lemma isCompletePVMSystem_embed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n m : ℕ} (hm : 2 ≤ m)
    {E : Input4 → Output2 → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) :
    IsCompletePVMSystem H (embedPVM (n := n) (m := m) E) := by
  refine ⟨fun i a ↦ ?_, fun i a₁ a₂ hne ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [embedPVM]
    split_ifs with ha
    · exact hE.1 _ _
    · exact ⟨IsIdempotentElem.zero, IsSelfAdjoint.zero _⟩
  · dsimp only [embedPVM]
    split_ifs with h1 h2
    · refine hE.2.1 _ ⟨a₁.1, h1⟩ ⟨a₂.1, h2⟩ fun h ↦ hne ?_
      apply Fin.ext
      simpa using congrArg (fun x : Output2 ↦ x.1) h
    · simp
    · simp
    · simp
  · let f : Output2 → Fin m := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hm⟩
    have hf_inj : ∀ a₁ ∈ (Finset.univ : Finset Output2), ∀ a₂ ∈ (Finset.univ : Finset Output2),
        f a₁ = f a₂ → a₁ = a₂ := fun a₁ _ a₂ _ h ↦ by
      apply Fin.ext
      simpa [f] using congrArg (fun x : Fin m ↦ x.1) h
    calc ∑ a : Fin m, embedPVM E i a
        = ∑ a ∈ Finset.univ.image f, embedPVM E i a := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
            dsimp only [embedPVM]
            by_cases hlt : a.1 < 2
            · exfalso
              exact ha (Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            · simp [hlt]
      _ = ∑ a : Output2, embedPVM E i (f a) := Finset.sum_image hf_inj
      _ = ∑ a : Output2, E (truncInput i) a :=
            Finset.sum_congr rfl fun a _ ↦ by dsimp [embedPVM, f]; simp [a.2]
      _ = 1 := hE.2.2 _

private lemma isCompletePVMSystem_restrict {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {n m : ℕ} (hn : 4 ≤ n)
    {E : Fin n → Fin m → H →L[ℂ] H} (hE : IsCompletePVMSystem H E) :
    IsCompletePVMSystem H (restrictPVM hn E) := by
  let s (a : Output2) : Finset (Fin m) := Finset.univ.filter fun a' ↦ truncOutput a' = a
  have hrew (i : Input4) (a : Output2) :
      restrictPVM hn E i a = ∑ a' ∈ s a, E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a' := by
    dsimp [restrictPVM, s]
    rw [← Finset.sum_filter]
  refine ⟨fun i a ↦ ?_, fun i a₁ a₂ hne ↦ ?_, fun i ↦ ?_⟩
  · rw [hrew]
    refine ⟨?_, ?_⟩
    · change (∑ a' ∈ s a, E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a') *
        (∑ b' ∈ s a, E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ b') = _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' ha' ↦ ?_
      rw [Finset.mul_sum, Finset.sum_eq_single a']
      · exact (hE.1 _ a').isIdempotentElem.eq
      · intro b' _ hba; exact hE.2.1 _ a' b' (Ne.symm hba)
      · intro hnot; exact (hnot ha').elim
    · change star (∑ a' ∈ s a, E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a') = _
      rw [star_sum]
      exact Finset.sum_congr rfl fun a' _ ↦ (hE.1 _ a').isSelfAdjoint.star_eq
  · rw [hrew, hrew, Finset.sum_mul]
    refine Finset.sum_eq_zero fun a' ha' ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun b' hb' ↦ hE.2.1 _ a' b' fun heq ↦ ?_
    subst heq
    exact hne ((Finset.mem_filter.mp ha').2.symm.trans (Finset.mem_filter.mp hb').2)
  · dsimp only [restrictPVM]
    rw [Finset.sum_comm]
    have hsum_a (a' : Fin m) :
        (∑ a : Output2, if truncOutput a' = a then E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a' else 0) =
          E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a' := by
      rw [Finset.sum_eq_single (truncOutput a')]
      · simp
      · intro a _ ha; simp [Ne.symm ha]
      · simp
    simp_rw [hsum_a]
    exact hE.2.2 _

/-- `embedBehavior` preserves `FiniteTensorCorrelations` ($C_q$). -/
theorem embedBehavior_mem_finiteTensorCorrelations (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    {p : BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hp : p ∈ FiniteTensorCorrelations Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
      FiniteTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) := by
  obtain ⟨dA, dB, hdA, hdB, E, F, ξ, hE, hF, hξ, rfl⟩ := hp
  refine ⟨dA, dB, hdA, hdB, embedPVM E, embedPVM F, ξ,
    isCompletePVMSystem_embed hmA hE, isCompletePVMSystem_embed hmB hF, hξ, ?_⟩
  ext i j a b
  rw [embedBehavior_eq_trunc, pvmCorrelationTable_apply]
  dsimp only [embedPVM]
  by_cases ha : a.1 < 2
  · by_cases hb : b.1 < 2
    · simp only [ha, hb, ↓reduceDIte, pvmCorrelationTable_apply]
    · simp [ha, hb]
  · simp [ha]

/-- `restrictBehavior` preserves `FiniteTensorCorrelations` ($C_q$). -/
theorem restrictBehavior_mem_finiteTensorCorrelations (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    {q : BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB)}
    (hq : q ∈ FiniteTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :
    restrictBehavior hnA hnB q ∈ FiniteTensorCorrelations Input4 Input4 Output2 Output2 := by
  obtain ⟨dA, dB, hdA, hdB, E, F, ξ, hE, hF, hξ, rfl⟩ := hq
  refine ⟨dA, dB, hdA, hdB, restrictPVM hnA E, restrictPVM hnB F, ξ,
    isCompletePVMSystem_restrict hnA hE, isCompletePVMSystem_restrict hnB hF, hξ, ?_⟩
  ext i j a b
  rw [restrictBehavior_eq_trunc, pvmCorrelationTable_apply]
  dsimp only [restrictPVM]
  rw [tensorLeftCLM_sum, tensorRightCLM_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases hA : truncOutput a' = a <;> by_cases hB : truncOutput b' = b <;>
    simp [hA, hB, pvmCorrelationTable_apply]

/-- `embedBehavior` preserves `CommutingOperatorCorrelations` ($C_{qc}$). -/
theorem embedBehavior_mem_commutingOperatorCorrelations (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    {p : BipartiteCorrelation Input4 Input4 Output2 Output2}
    (hp : p ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
      CommutingOperatorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) := by
  obtain ⟨H, _, _, _, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩ := hp
  refine ⟨H, inferInstance, inferInstance, inferInstance, embedPVM E, embedPVM F, ξ,
    isCompletePVMSystem_embed hmA hE, isCompletePVMSystem_embed hmB hF,
    fun i j a b ↦ by dsimp [embedPVM]; split_ifs <;> simp [hcomm], hξ, ?_⟩
  ext i j a b
  rw [embedBehavior_eq_trunc, pvmCorrelationTable_apply]
  dsimp only [embedPVM]
  by_cases ha : a.1 < 2
  · by_cases hb : b.1 < 2
    · simp only [ha, hb, ↓reduceDIte, pvmCorrelationTable_apply]
    · simp [ha, hb]
  · simp [ha]

/-- `restrictBehavior` preserves `CommutingOperatorCorrelations` ($C_{qc}$). -/
theorem restrictBehavior_mem_commutingOperatorCorrelations (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    {q : BipartiteCorrelation (Fin nA) (Fin nB) (Fin mA) (Fin mB)}
    (hq : q ∈ CommutingOperatorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :
    restrictBehavior hnA hnB q ∈
      CommutingOperatorCorrelations Input4 Input4 Output2 Output2 := by
  obtain ⟨H, _, _, _, E, F, ξ, hE, hF, hcomm, hξ, rfl⟩ := hq
  refine ⟨H, inferInstance, inferInstance, inferInstance, restrictPVM hnA E, restrictPVM hnB F,
    ξ, isCompletePVMSystem_restrict hnA hE, isCompletePVMSystem_restrict hnB hF,
    fun i j a b ↦ by
      dsimp only [restrictPVM]
      let fA (a' : Fin mA) :=
        if truncOutput a' = a then E ⟨i.1, lt_of_lt_of_le i.2 hnA⟩ a' else 0
      let fB (b' : Fin mB) :=
        if truncOutput b' = b then F ⟨j.1, lt_of_lt_of_le j.2 hnB⟩ b' else 0
      change (∑ a' : Fin mA, fA a') * (∑ b' : Fin mB, fB b') =
        (∑ b' : Fin mB, fB b') * (∑ a' : Fin mA, fA a')
      calc (∑ a' : Fin mA, fA a') * (∑ b' : Fin mB, fB b')
          = ∑ a' : Fin mA, ∑ b' : Fin mB, fA a' * fB b' := by
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun a' _ ↦ Finset.mul_sum _ _ _
        _ = ∑ a' : Fin mA, ∑ b' : Fin mB, fB b' * fA a' := by
              refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
              dsimp only [fA, fB]
              by_cases hA : truncOutput a' = a <;> by_cases hB : truncOutput b' = b <;>
                simp [hA, hB, hcomm]
        _ = ∑ b' : Fin mB, ∑ a' : Fin mA, fB b' * fA a' := Finset.sum_comm
        _ = (∑ b' : Fin mB, fB b') * (∑ a' : Fin mA, fA a') := by
              symm
              rw [Finset.sum_mul]
              exact Finset.sum_congr rfl fun b' _ ↦ Finset.mul_sum _ _ _,
    hξ, ?_⟩
  ext i j a b
  rw [restrictBehavior_eq_trunc, pvmCorrelationTable_apply]
  dsimp only [restrictPVM]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
  by_cases hA : truncOutput a' = a <;> by_cases hB : truncOutput b' = b <;>
    simp [hA, hB, pvmCorrelationTable_apply]

/-- `embedBehavior` reflects and preserves membership in `FiniteTensorCorrelations` ($C_q$). -/
theorem embedBehavior_mem_finiteTensorCorrelations_iff (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (hmA : 2 ≤ mA) (hmB : 2 ≤ mB) (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
      FiniteTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) ↔
      p ∈ FiniteTensorCorrelations Input4 Input4 Output2 Output2 :=
  ⟨fun h ↦ restrictBehavior_embedBehavior hnA hnB hmA hmB p ▸
      restrictBehavior_mem_finiteTensorCorrelations hnA hnB h,
    embedBehavior_mem_finiteTensorCorrelations hmA hmB⟩

/-- `embedBehavior` reflects and preserves membership in `ApproxTensorCorrelations` ($C_{qa}$). -/
theorem embedBehavior_mem_approxTensorCorrelations_iff (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (hmA : 2 ≤ mA) (hmB : 2 ≤ mB) (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
      ApproxTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) ↔
      p ∈ ApproxTensorCorrelations Input4 Input4 Output2 Output2 := by
  constructor
  · intro h
    have hmap :
        restrictBehavior hnA hnB
            (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p) ∈
          closure (restrictBehavior hnA hnB ''
            FiniteTensorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB)) :=
      image_closure_subset_closure_image (continuous_restrictBehavior hnA hnB)
        ⟨embedBehavior p, h, rfl⟩
    rw [restrictBehavior_embedBehavior hnA hnB hmA hmB] at hmap
    exact closure_mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact restrictBehavior_mem_finiteTensorCorrelations hnA hnB hq) hmap
  · intro h
    have hmap : embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
        closure (embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) ''
          FiniteTensorCorrelations Input4 Input4 Output2 Output2) :=
      image_closure_subset_closure_image continuous_embedBehavior ⟨p, h, rfl⟩
    exact closure_mono (by
      rintro _ ⟨q, hq, rfl⟩
      exact embedBehavior_mem_finiteTensorCorrelations hmA hmB hq) hmap

/-- `embedBehavior` reflects and preserves membership in `CommutingOperatorCorrelations`
($C_{qc}$). -/
theorem embedBehavior_mem_commutingOperatorCorrelations_iff (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (hmA : 2 ≤ mA) (hmB : 2 ≤ mB) (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
      CommutingOperatorCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) ↔
      p ∈ CommutingOperatorCorrelations Input4 Input4 Output2 Output2 :=
  ⟨fun h ↦ restrictBehavior_embedBehavior hnA hnB hmA hmB p ▸
      restrictBehavior_mem_commutingOperatorCorrelations hnA hnB h,
    embedBehavior_mem_commutingOperatorCorrelations hmA hmB⟩

/-- Duplicating inputs with `embedBehavior` (for binary outputs `mA = mB = 2`) preserves
synchrony (`supp:cor:larger-scenarios` / `supp:cor:synchronous-threshold`). -/
theorem isSynchronous_embedBehavior {n : ℕ}
    {p : BipartiteCorrelation Input4 Input4 Output2 Output2} (hp : IsSynchronous p) :
    IsSynchronous (embedBehavior (nA := n) (nB := n) (mA := 2) (mB := 2) p) := by
  rw [isSynchronous_iff] at hp ⊢
  intro i a b hab
  rw [embedBehavior_eq_trunc]
  simp only [a.2, b.2, ↓reduceDIte]
  exact hp _ a b hab

private lemma isFiniteDimPOVM_embed {d n m : ℕ} (hm : 2 ≤ m)
    {E : Input4 → Output2 → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsFiniteDimPOVM E) :
    IsFiniteDimPOVM (embedPVM (n := n) (m := m) E) := by
  rw [isFiniteDimPOVM_iff] at hE ⊢
  refine ⟨fun i a ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [embedPVM]
    split_ifs with ha
    · exact hE.1 _ _
    · exact le_rfl
  · let f : Output2 → Fin m := fun a ↦ ⟨a.1, lt_of_lt_of_le a.2 hm⟩
    have hf_inj : ∀ a₁ ∈ (Finset.univ : Finset Output2), ∀ a₂ ∈ (Finset.univ : Finset Output2),
        f a₁ = f a₂ → a₁ = a₂ := fun a₁ _ a₂ _ h ↦ by
      apply Fin.ext
      simpa [f] using congrArg (fun x : Fin m ↦ x.1) h
    calc ∑ a : Fin m, embedPVM E i a
        = ∑ a ∈ Finset.univ.image f, embedPVM E i a := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha ↦ ?_
            dsimp only [embedPVM]
            by_cases hlt : a.1 < 2
            · exfalso
              exact ha (Finset.mem_image.mpr ⟨⟨a.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            · simp [hlt]
      _ = ∑ a : Output2, embedPVM E i (f a) := Finset.sum_image hf_inj
      _ = ∑ a : Output2, E (truncInput i) a :=
            Finset.sum_congr rfl fun a _ ↦ by dsimp [embedPVM, f]; simp [a.2]
      _ = 1 := hE.2 _

private lemma isFiniteDimPOVM_restrict {d n m : ℕ} (hn : 4 ≤ n)
    {E : Fin n → Fin m → EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)}
    (hE : IsFiniteDimPOVM E) :
    IsFiniteDimPOVM (restrictPVM hn E) := by
  rw [isFiniteDimPOVM_iff] at hE ⊢
  refine ⟨fun i a ↦ Finset.sum_nonneg fun a' _ ↦ by
      split_ifs; exacts [hE.1 _ _, le_rfl],
    fun i ↦ ?_⟩
  dsimp only [restrictPVM]
  rw [Finset.sum_comm]
  have hsum_a (a' : Fin m) :
      (∑ a : Output2, if truncOutput a' = a then E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a' else 0) =
        E ⟨i.1, lt_of_lt_of_le i.2 hn⟩ a' := by
    rw [Finset.sum_eq_single (truncOutput a')]
    · simp
    · intro a _ ha; simp [Ne.symm ha]
    · simp
  simp_rw [hsum_a]
  exact hE.2 _

private lemma finTrace_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] (s : Finset κ)
    (T : κ → EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :
    finTrace (∑ k ∈ s, T k) = ∑ k ∈ s, finTrace (T k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finTrace_def]
  | insert k s hk ih => rw [Finset.sum_insert hk, finTrace_add, ih, Finset.sum_insert hk]

/-- `embedBehavior` reflects and preserves membership in `MixedPOVMCorrelations` (`eq:model`). -/
theorem embedBehavior_mem_mixedPOVMCorrelations_iff (hnA : 4 ≤ nA) (hnB : 4 ≤ nB)
    (hmA : 2 ≤ mA) (hmB : 2 ≤ mB) (p : BipartiteCorrelation Input4 Input4 Output2 Output2) :
    embedBehavior (nA := nA) (nB := nB) (mA := mA) (mB := mB) p ∈
      MixedPOVMCorrelations (Fin nA) (Fin nB) (Fin mA) (Fin mB) ↔
      p ∈ MixedPOVMCorrelations Input4 Input4 Output2 Output2 := by
  constructor
  · intro h
    rw [mem_mixedPOVMCorrelations_iff] at h ⊢
    obtain ⟨dA, dB, h⟩ := h
    rw [mem_fixedDimQuantumCorrelations_iff] at h
    obtain ⟨hdA, hdB, ρ, E, G, hρ, hE, hG, hq⟩ := h
    refine ⟨dA, dB, ?_⟩
    rw [mem_fixedDimQuantumCorrelations_iff]
    refine ⟨hdA, hdB, ρ, restrictPVM hnA E, restrictPVM hnB G,
      hρ, isFiniteDimPOVM_restrict hnA hE, isFiniteDimPOVM_restrict hnB hG, ?_⟩
    rw [← restrictBehavior_embedBehavior hnA hnB hmA hmB p, hq]
    ext i j a b
    rw [restrictBehavior_eq_trunc, povmCorrelationTable_apply]
    dsimp only [restrictPVM]
    rw [tensorLeftCLM_sum, tensorRightCLM_sum, Finset.sum_mul, Finset.mul_sum, finTrace_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, finTrace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun b' _ ↦ ?_
    by_cases hA : truncOutput a' = a <;> by_cases hB : truncOutput b' = b <;>
      simp [hA, hB, povmCorrelationTable_apply, finTrace_def]
  · intro h
    rw [mem_mixedPOVMCorrelations_iff] at h ⊢
    obtain ⟨dA, dB, h⟩ := h
    rw [mem_fixedDimQuantumCorrelations_iff] at h
    obtain ⟨hdA, hdB, ρ, E, G, hρ, hE, hG, rfl⟩ := h
    refine ⟨dA, dB, ?_⟩
    rw [mem_fixedDimQuantumCorrelations_iff]
    refine ⟨hdA, hdB, ρ, embedPVM E, embedPVM G,
      hρ, isFiniteDimPOVM_embed hmA hE, isFiniteDimPOVM_embed hmB hG, ?_⟩
    ext i j a b
    rw [embedBehavior_eq_trunc, povmCorrelationTable_apply]
    dsimp only [embedPVM]
    by_cases ha : a.1 < 2
    · by_cases hb : b.1 < 2
      · simp only [ha, hb, ↓reduceDIte, povmCorrelationTable_apply]
      · simp [ha, hb, finTrace_def]
    · simp [ha, finTrace_def]

end ScenarioTransfer

end Papers.arxiv_2609_18865
