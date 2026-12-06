module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Miller and Rémi A. Chou,
"Secret Sharing with Additive Access Structures from Correlated Random Variables",
arXiv:2601.09640 (v1), https://arxiv.org/abs/2601.09640. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_09640.Typicality
public import Papers.arxiv_2601_09640.VariationalDistance

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Pi
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Random Binning Reliability and Secrecy Variational Distance Bounds

Formalization of Section IV (Subsections IV-A, IV-B, and IV-C) of Miller and Chou, "Secret Sharing
with Additive Access Structures from Correlated Random Variables" (arXiv:2601.09640v1):
joint-typicality decoders, uniform random binning variance bounds, expected reliability and secrecy
variational distance bounds, and existence of good per-AAS and universal binning configurations.

## Main declarations

- `decodeCandidates`, `decodeSeq`, `decodeSecret`, `seqDecodingErrorProb`, `jointMSU`.
- `avg_ite_eval_eq`, `avg_ite_eval_mul_ite_eval_eq`, `avg_ite_collision_eq`,
  `avg_sq_sum_weighted_centered_ite_le`, `avg_abs_sum_weighted_centered_ite_le`.
- `avg_seqDecodingErrorProb_le`, `avg_jointMSU_toReal_eq`, `avg_pmfVariationalDist_jointMSU_le`.
- `BinningConfig`, `binningMsgPrefix`, `binningSecretPrefix`,
  `avg_binningConfig_seqDecodingErrorProb_le`,
  `avg_binningConfig_pmfVariationalDist_jointMSU_le`, `exists_good_binningConfig`,
  `exists_universal_binningConfig`, `exists_universal_binningConfig_active`,
  `strategyOfEncodings`, `exists_good_strategyOfEncodings`, `universalBinningStrategy`.

## Source correspondence

In `main.tex`:
- Section IV-A (Eq. (1), Eq. (3), lines 214–256): `BinningConfig`, `binningMsgPrefix`,
  `binningSecretPrefix`, `decodeSeq`, `decodeSecret`, `strategyOfEncodings`.
- Section IV-B (Eq. (4), Eq. (8), Eq. (9), lines 257–455): `decodeSeqErrorEvent0`,
  `decodeSeqErrorEvent1`, `avg_ite_collision_eq`, `avg_seqDecodingErrorProb_le`.
- Section IV-C (Eq. (12), Eq. (13), Eq. (17), Eq. (18), Eq. (20), Eq. (21), Eq. (22), Eq. (23),
  Eq. (24), lines 456–916): `jointMSU`, `avg_jointMSU_toReal_eq`,
  `avg_sq_sum_weighted_centered_ite_le`, `avg_abs_sum_weighted_centered_ite_le`,
  `avg_pmfVariationalDist_jointMSU_le`, `exists_good_binningConfig`,
  `exists_universal_binningConfig`, `exists_good_strategyOfEncodings`.
-/

public section
noncomputable section
namespace Papers.arxiv_2601_09640
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set InformationTheory

section JointTypicalityDecoding
variable {L Y M S : Type*} {X : L → Type*}
private lemma pmf_map_equiv_apply {γ δ : Type*} (e : γ ≃ δ) (q : PMF γ) (d : δ) : (q.map e) d = q
    (e.symm d) := by
  classical rw [PMF.map_apply, tsum_eq_single (e.symm d)]
  · simp
  · intro c hc
    have hne : d ≠ e c := by rintro rfl; exact hc (Equiv.symm_apply_apply e c).symm
    simp [hne]
private lemma pmf_pi_succ {γ : Type*} (q : PMF γ) (n : ℕ) : PMF.pi (fun _ : Fin (n + 1) ↦ q) =
    (q.prod (PMF.pi (fun _ : Fin n ↦ q))).map (Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ)) := by
  ext x
  rw [pmf_map_equiv_apply, PMF.prod_apply, PMF.pi_apply, PMF.pi_apply, Fin.prod_univ_succ]; rfl
private lemma pmf_prod_map {γ₁ γ₂ δ₁ δ₂ : Type*} (q₁ : PMF γ₁) (q₂ : PMF γ₂)
    (f₁ : γ₁ → δ₁) (f₂ : γ₂ → δ₂) :
    (q₁.prod q₂).map (Prod.map f₁ f₂) = (q₁.map f₁).prod (q₂.map f₂) := by
  ext ⟨d₁, d₂⟩
  classical
  rw [PMF.prod_apply, PMF.map_apply, PMF.map_apply, PMF.map_apply, tsum_prod',
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun c₁ ↦ ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun c₂ ↦ ?_
  by_cases h₁ : d₁ = f₁ c₁ <;> by_cases h₂ : d₂ = f₂ c₂ <;> simp [Prod.map, h₁, h₂]
private lemma pmf_pi_const_map {γ δ : Type*} (q : PMF γ) (f : γ → δ) (n : ℕ) : (PMF.pi (fun _ : Fin
    n ↦ q)).map (fun ω i ↦ f (ω i)) = PMF.pi (fun _ : Fin n ↦ q.map f) := by
  induction n with
  | zero =>
    ext z; classical
    rw [PMF.map_apply, PMF.pi_apply, Finset.univ_eq_empty, Finset.prod_empty, tsum_fintype,
      Finset.univ_unique, Finset.sum_singleton]
    simp [Subsingleton.elim z (fun i ↦ f ((default : Fin 0 → γ) i)), PMF.pi_apply]
  | succ n ih =>
    rw [pmf_pi_succ, pmf_pi_succ, PMF.map_comp]
    have hcomp : ((fun ω (i : Fin (n + 1)) ↦ f (ω i)) ∘ Fin.consEquiv (fun _ : Fin (n + 1) ↦ γ)) =
        Fin.consEquiv (fun _ : Fin (n + 1) ↦ δ) ∘ Prod.map f (fun ω (i : Fin n) ↦ f (ω i)) := by
      funext ⟨u, y⟩; ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [hcomp, ← PMF.map_comp, pmf_prod_map, ih]
section Decoders
variable [DecidableEq L] [Fintype Y] [DecidableEq Y] [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
/-- Decoding error event $\mathcal{E}_0$ (Section IV-B, line 261). -/
def decodeSeqErrorEvent0 (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) : Set (Fin n
  → (Y × (∀ l : L, X l))) := {ω | (fun i ↦ (dmsBlockCoalitionRV n A ω i, dmsBlockDealerRV n ω i)) ∉
  typicalSet (dmsCoalitionDealerPMF p A) n ε}
/-- Decoding error event $\mathcal{E}_1$ (Section IV-B, lines 262–266). -/
def decodeSeqErrorEvent1 (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n
  → Y) → M) : Set (Fin n → (Y × (∀ l : L, X l))) := {ω | ∃ yhat : Fin n → Y, yhat ≠
  dmsBlockDealerRV n ω ∧ yhat ∈ condTypicalSet (dmsCoalitionDealerPMF p A) n ε (dmsBlockCoalitionRV
  n A ω) ∧ g yhat = g (dmsBlockDealerRV n ω)}
variable [DecidableEq M]
/-- Conditionally typical candidates matching $g(\hat{y}^n) = m$ (Section IV-A). -/
def decodeCandidates (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n → Y)
  → M) (xA : Fin n → ∀ l : A, X l.1) (m : M) : Finset (Fin n → Y) := (condTypicalSet
  (dmsCoalitionDealerPMF p A) n ε xA).filter fun y : Fin n → Y ↦ g y = m
/-- Definitional unfolding of `decodeCandidates`. -/
lemma decodeCandidates_def (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin
    n → Y) → M) (xA : Fin n → ∀ l : A, X l.1) (m : M) : decodeCandidates p n ε A g xA m =
    (condTypicalSet (dmsCoalitionDealerPMF p A) n ε xA).filter fun y : Fin n → Y ↦ g y = m := by rfl
@[grind =] lemma mem_decodeCandidates_iff {p : PMF (Y × (∀ l : L, X l))} {n : ℕ} {ε : ℝ} {A :
    Finset L} {g : (Fin n → Y) → M} {xA : Fin n → ∀ l : A, X l.1} {m : M} {y : Fin n → Y} : y ∈
    decodeCandidates p n ε A g xA m ↔ y ∈ condTypicalSet (dmsCoalitionDealerPMF p A) n ε xA ∧ g y =
    m := by
  simp [decodeCandidates_def]
/-- Joint-typicality sequence decoder $\hat{y}^n(\mathcal{A})$ (Section IV-A, lines 248–253). -/
def decodeSeq (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n → Y) → M)
  (xA : Fin n → ∀ l : A, X l.1) (m : M) : Option (Fin n → Y) := if h : (decodeCandidates p n ε A g
  xA m).card = 1 then some (Finset.card_eq_one.mp h).choose else none
/-- Definitional unfolding of `decodeSeq`. -/
lemma decodeSeq_def (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n → Y)
    → M) (xA : Fin n → ∀ l : A, X l.1) (m : M) : decodeSeq p n ε A g xA m = if h :
    (decodeCandidates p n ε A g xA m).card = 1 then some (Finset.card_eq_one.mp h).choose else none
    := by rfl
/-- `decodeSeq p n ε A g xA m = some y` iff `decodeCandidates p n ε A g xA m = {y}`. -/
theorem decodeSeq_eq_some_iff {p : PMF (Y × (∀ l : L, X l))} {n : ℕ} {ε : ℝ} {A : Finset L} {g :
    (Fin n → Y) → M} {xA : Fin n → ∀ l : A, X l.1} {m : M} {y : Fin n → Y} : decodeSeq p n ε A g xA
    m = some y ↔ decodeCandidates p n ε A g xA m = {y} := by
  rw [decodeSeq_def]; split_ifs with h
  · have hspec := (Finset.card_eq_one.mp h).choose_spec
    simp only [Option.some.injEq]
    exact ⟨fun hy ↦ hy ▸ hspec, fun hy ↦ Finset.singleton_injective (hspec.symm.trans hy)⟩
  · refine ⟨fun hnone ↦ by simp at hnone, fun hy ↦ ?_⟩
    exact False.elim (h (by rw [hy, Finset.card_singleton]))
/-- Joint-typicality secret decoder $\hat{S}(\mathcal{A}) = h(\hat{y}^n(\mathcal{A}))$. -/
def decodeSecret (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n → Y) →
  M) (h : (Fin n → Y) → S) (xA : Fin n → ∀ l : A, X l.1) (m : M) : Option S := (decodeSeq p n ε A g
  xA m).map h
/-- Definitional unfolding of `decodeSecret`. -/
lemma decodeSecret_def (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n →
    Y) → M) (h : (Fin n → Y) → S) (xA : Fin n → ∀ l : A, X l.1) (m : M) : decodeSecret p n ε A g h
    xA m = (decodeSeq p n ε A g xA m).map h := by rfl
/-- If `decodeSeq` recovers `some y`, then `decodeSecret` recovers `some (h y)`. -/
theorem decodeSecret_eq_some_of_decodeSeq_eq_some
    {p : PMF (Y × (∀ l : L, X l))} {n : ℕ} {ε : ℝ} {A : Finset L}
    {g : (Fin n → Y) → M} {h : (Fin n → Y) → S} {xA : Fin n → ∀ l : A, X l.1}
    {m : M} {y : Fin n → Y} (hd : decodeSeq p n ε A g xA m = some y) :
    decodeSecret p n ε A g h xA m = some (h y) := by simp [decodeSecret_def, hd]
/-- **Secret decoding error inclusion** (Section IV-C, lines 912–916). -/
theorem decodeSecret_ne_some_subset_decodeSeq_ne_some (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε :
  ℝ) (A : Finset L) (g : (Fin n → Y) → M) (h : (Fin n → Y) → S) : {ω : Fin n → (Y × (∀ l : L, X l))
  | decodeSecret p n ε A g h (dmsBlockCoalitionRV n A ω) (g (dmsBlockDealerRV n ω)) ≠ some (h
  (dmsBlockDealerRV n ω))} ⊆ {ω : Fin n → (Y × (∀ l : L, X l)) | decodeSeq p n ε A g
  (dmsBlockCoalitionRV n A ω) (g (dmsBlockDealerRV n ω)) ≠ some (dmsBlockDealerRV n ω)} := fun _
  hne hseq ↦ hne (decodeSecret_eq_some_of_decodeSeq_eq_some hseq)
/-- Pointwise characterization of sequence decoding failure. -/
theorem decodeSeq_ne_some_iff {p : PMF (Y × (∀ l : L, X l))} {n : ℕ} {ε : ℝ} {A : Finset L} {g :
    (Fin n → Y) → M} {xA : Fin n → ∀ l : A, X l.1} {y : Fin n → Y} : decodeSeq p n ε A g xA (g y) ≠
    some y ↔ (fun i ↦ (xA i, y i)) ∉ typicalSet (dmsCoalitionDealerPMF p A) n ε ∨ ∃ yhat ∈
    (condTypicalSet (dmsCoalitionDealerPMF p A) n ε xA).erase y, g yhat = g y := by
  rw [ne_eq, decodeSeq_eq_some_iff, Finset.eq_singleton_iff_unique_mem]
  simp only [mem_decodeCandidates_iff, mem_condTypicalSet_iff, and_true, Finset.mem_erase]
  by_cases htyp : (fun i ↦ (xA i, y i)) ∈ typicalSet (dmsCoalitionDealerPMF p A) n ε
  · simp only [htyp, true_and, not_true_eq_false, false_or, not_forall]
    exact ⟨fun ⟨yhat, ⟨hyhat, hgy⟩, hne⟩ ↦ ⟨yhat, ⟨hne, hyhat⟩, hgy⟩, fun ⟨yhat, ⟨hne, hyhat⟩, hgy⟩
      ↦ ⟨yhat, ⟨hyhat, hgy⟩, hne⟩⟩
  · simp [htyp]
/-- **Decomposition of sequence decoding error into $\mathcal{E}_0 \cup \mathcal{E}_1$**
(Section IV-B, lines 259–267). -/
theorem decodeSeq_ne_some_subset_errorEvents (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A :
    Finset L) (g : (Fin n → Y) → M) : {ω : Fin n → (Y × (∀ l : L, X l)) | decodeSeq p n ε A g
    (dmsBlockCoalitionRV n A ω) (g (dmsBlockDealerRV n ω)) ≠ some (dmsBlockDealerRV n ω)} ⊆
    decodeSeqErrorEvent0 p n ε A ∪ decodeSeqErrorEvent1 p n ε A g := by
  intro ω hω
  rcases decodeSeq_ne_some_iff.mp hω with h0 | ⟨yhat, hyhat, hgy⟩
  · exact Or.inl h0
  · rw [Finset.mem_erase] at hyhat; exact Or.inr ⟨yhat, hyhat.1, hyhat.2, hgy⟩
/-- Sequence decoding error probability $\mathbb{P}[\hat{Y}^n(\mathcal{A}) \ne Y^n]$. -/
def seqDecodingErrorProb (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n
  → Y) → M) : ℝ := ∑ z : Fin n → ((∀ l : A, X l.1) × Y), (PMF.pi (fun _ : Fin n ↦
  dmsCoalitionDealerPMF p A) z).toReal * if decodeSeq p n ε A g (fun i ↦ (z i).1) (g (fun i ↦ (z
  i).2)) ≠ some (fun i ↦ (z i).2) then 1 else 0
/-- Definitional unfolding of `seqDecodingErrorProb`. -/
lemma seqDecodingErrorProb_def (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g :
    (Fin n → Y) → M) : seqDecodingErrorProb p n ε A g = ∑ z : Fin n → ((∀ l : A, X l.1) × Y),
    (PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p A) z).toReal * if decodeSeq p n ε A g (fun i ↦
    (z i).1) (g (fun i ↦ (z i).2)) ≠ some (fun i ↦ (z i).2) then 1 else 0 := by rfl
/-- `seqDecodingErrorProb` is nonnegative. -/
theorem seqDecodingErrorProb_nonneg (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L)
  (g : (Fin n → Y) → M) : 0 ≤ seqDecodingErrorProb p n ε A g := Finset.sum_nonneg fun _ _ ↦
  mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith)
/-- `seqDecodingErrorProb` equals the real measure of the sequence decoding failure event. -/
theorem seqDecodingErrorProb_eq_measureReal [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l,
    MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] (p : PMF (Y × (∀ l : L, X l))) (n
    : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n → Y) → M) : seqDecodingErrorProb p n ε A g =
    ((dmsBlockPMF p n).toMeasure).real {ω | decodeSeq p n ε A g (dmsBlockCoalitionRV n A ω) (g
    (dmsBlockDealerRV n ω)) ≠ some (dmsBlockDealerRV n ω)} := by
  let f : (Fin n → (Y × (∀ l : L, X l))) → (Fin n → ((∀ l : A, X l.1) × Y)) := fun ω i ↦
    (dmsCoalitionRV A (ω i), dmsDealerRV (ω i))
  have hf : Measurable f := measurable_pi_iff.mpr fun i ↦ ((measurable_dmsCoalitionRV A).prodMk
    measurable_dmsDealerRV).comp (measurable_pi_apply i)
  let E : Finset (Fin n → ((∀ l : A, X l.1) × Y)) := Finset.univ.filter fun z ↦ decodeSeq p n ε A g
    (fun i ↦ (z i).1) (g (fun i ↦ (z i).2)) ≠ some (fun i ↦ (z i).2)
  have hpre : ({ω | decodeSeq p n ε A g (dmsBlockCoalitionRV n A ω) (g (dmsBlockDealerRV n ω)) ≠
      some (dmsBlockDealerRV n ω)} : Set (Fin n → (Y × (∀ l : L, X l)))) = f ⁻¹' (E : Set _) := by
    ext ω
    simp [E, f, dmsBlockCoalitionRV_def, dmsBlockDealerRV_def, dmsCoalitionRV_def]
  have hmap : (dmsBlockPMF p n).map f = PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p A) := by
    rw [dmsBlockPMF_def, dmsCoalitionDealerPMF_def]
    exact pmf_pi_const_map p (fun ω ↦ (dmsCoalitionRV A ω, dmsDealerRV ω)) n
  rw [hpre, Measure.real, ← Measure.map_apply hf E.measurableSet, PMF.toMeasure_map _ _ hf, hmap,
    PMF.toMeasure_apply_finset, ENNReal.toReal_sum fun z _ ↦ (PMF.pi (fun _ : Fin n ↦
    dmsCoalitionDealerPMF p A)).apply_ne_top z, Finset.sum_filter, seqDecodingErrorProb_def]
  exact Finset.sum_congr rfl fun z _ ↦ by split_ifs <;> ring
/-- **Secret decoding error probability is bounded by sequence decoding error probability**
(Section IV-C, lines 912–916). -/
theorem secretDecodingErrorProb_le_seqDecodingErrorProb [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) (g : (Fin n → Y) → M) (h : (Fin n
    → Y) → S) : ((dmsBlockPMF p n).toMeasure).real {ω | decodeSecret p n ε A g h
    (dmsBlockCoalitionRV n A ω) (g (dmsBlockDealerRV n ω)) ≠ some (h (dmsBlockDealerRV n ω))} ≤
    seqDecodingErrorProb p n ε A g := by
  rw [seqDecodingErrorProb_eq_measureReal]
  exact measureReal_mono (decodeSecret_ne_some_subset_decodeSeq_ne_some p n ε A g h)
end Decoders
end JointTypicalityDecoding
/-! ### 3. Random Binning Moments, Reliability, and Secrecy Variational Distance Bounds -/
section UniformFunctionMoments
variable {D B : Type*} [Fintype D] [DecidableEq D] [Fintype B] [DecidableEq B] [Nonempty B]
/-- **1-point uniform function evaluation probability**:
$\frac{1}{|B^D|} \sum_{f : D \to B} \mathbf{1}\{f(y_0) = b_0\} = \frac{1}{|B|}$. -/
theorem avg_ite_eval_eq (y₀ : D) (b₀ : B) : ((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D → B, (if f y₀
    = b₀ then (1 : ℝ) else 0) = (Fintype.card B : ℝ)⁻¹ := by
  let e : (D → B) ≃ B × ({y : D // y ≠ y₀} → B) := Equiv.piSplitAt y₀ (fun _ : D ↦ B)
  have hcard : (Fintype.card (D → B) : ℝ) = (Fintype.card B : ℝ) * (Fintype.card ({y : D // y ≠ y₀}
      → B) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have hsum : (∑ f : D → B, (if f y₀ = b₀ then (1 : ℝ) else 0)) = (Fintype.card ({y : D // y ≠ y₀}
      → B) : ℝ) := by
    refine (e.sum_comp (fun p : B × ({y : D // y ≠ y₀} → B) ↦ if p.1 = b₀ then (1 : ℝ) else
      0)).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ b₀))
  have hR : (Fintype.card ({y : D // y ≠ y₀} → B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    Fintype.card_ne_zero
  rw [hcard, hsum, mul_inv, mul_assoc, inv_mul_cancel₀ hR, mul_one]
/-- **2-point uniform function independent evaluation probability**: for $y_1 \ne y_2$,
$\frac{1}{|B^D|} \sum_{f : D \to B} \mathbf{1}\{f(y_1) = b_1\} \mathbf{1}\{f(y_2) = b_2\} =
|B|^{-2}$. -/
theorem avg_ite_eval_mul_ite_eval_eq {y₁ y₂ : D} (hy : y₁ ≠ y₂) (b₁ b₂ : B) : ((Fintype.card (D →
    B) : ℝ)⁻¹) * ∑ f : D → B, (if f y₁ = b₁ then (1 : ℝ) else 0) * (if f y₂ = b₂ then (1 : ℝ) else
    0) = (Fintype.card B : ℝ)⁻¹ * (Fintype.card B : ℝ)⁻¹ := by
  let e₁ : (D → B) ≃ B × ({y : D // y ≠ y₁} → B) := Equiv.piSplitAt y₁ (fun _ : D ↦ B)
  let y₂' : {y : D // y ≠ y₁} := ⟨y₂, hy.symm⟩
  let e₂ : ({y : D // y ≠ y₁} → B) ≃ B × ({z : {y : D // y ≠ y₁} // z ≠ y₂'} → B) :=
    Equiv.piSplitAt y₂' (fun _ ↦ B)
  let e := e₁.trans (Equiv.prodCongrRight fun _ ↦ e₂)
  have hcard : (Fintype.card (D → B) : ℝ) = ((Fintype.card B : ℝ) * (Fintype.card B : ℝ)) *
      (Fintype.card ({z : {y : D // y ≠ y₁} // z ≠ y₂'} → B) : ℝ) := by
    rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul,
      mul_assoc]
  have hsum : (∑ f : D → B, (if f y₁ = b₁ then (1 : ℝ) else 0) * (if f y₂ = b₂ then (1 : ℝ) else
      0)) = (Fintype.card ({z : {y : D // y ≠ y₁} // z ≠ y₂'} → B) : ℝ) := by
    refine (e.sum_comp (fun p : B × (B × ({z : {y : D // y ≠ y₁} // z ≠ y₂'} → B)) ↦ (if p.1 = b₁
      then (1 : ℝ) else 0) * (if p.2.1 = b₂ then (1 : ℝ) else 0))).trans ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single b₁]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single b₂]
      · simp
      · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
      · intro h; exact False.elim (h (Finset.mem_univ b₂))
    · intro b _ hb; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ b₁))
  have hR : (Fintype.card ({z : {y : D // y ≠ y₁} // z ≠ y₂'} → B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    Fintype.card_ne_zero
  rw [hcard, hsum, mul_inv, mul_assoc, inv_mul_cancel₀ hR, mul_one, mul_inv]
/-- **Uniform random binning collision probability** (Eq. (9)). -/
theorem avg_ite_collision_eq {y₁ y₂ : D} (hy : y₁ ≠ y₂) : ((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D
    → B, (if f y₁ = f y₂ then (1 : ℝ) else 0) = (Fintype.card B : ℝ)⁻¹ := by
  have hdecomp : ∀ f : D → B, (if f y₁ = f y₂ then (1 : ℝ) else 0) = ∑ b : B, (if f y₁ = b then (1
      : ℝ) else 0) * (if f y₂ = b then (1 : ℝ) else 0) := fun f ↦ by
    rw [Finset.sum_eq_single (f y₂)]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  simp_rw [hdecomp]; rw [Finset.sum_comm, Finset.mul_sum]
  simp_rw [avg_ite_eval_mul_ite_eval_eq hy]
  have hB : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hB, one_mul]
private lemma avg_centered_ite_mul_eq_zero {y₁ y₂ : D} (hy : y₁ ≠ y₂) (b₀ : B) : ((Fintype.card (D
    → B) : ℝ)⁻¹) * ∑ f : D → B, ((if f y₁ = b₀ then (1 : ℝ) else 0) - (Fintype.card B : ℝ)⁻¹) *
    ((if f y₂ = b₀ then (1 : ℝ) else 0) - (Fintype.card B : ℝ)⁻¹) = 0 := by
  set pB : ℝ := (Fintype.card B : ℝ)⁻¹
  have hexp : ∀ f : D → B,
      ((if f y₁ = b₀ then (1 : ℝ) else 0) - pB) * ((if f y₂ = b₀ then (1 : ℝ) else 0) - pB) =
        (if f y₁ = b₀ then (1 : ℝ) else 0) * (if f y₂ = b₀ then (1 : ℝ) else 0) -
          pB * (if f y₁ = b₀ then (1 : ℝ) else 0) -
          pB * (if f y₂ = b₀ then (1 : ℝ) else 0) + pB ^ 2 := fun _ ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h12 := avg_ite_eval_mul_ite_eval_eq hy b₀ b₀; have h1 := avg_ite_eval_eq (D := D) y₁ b₀
  have h2 := avg_ite_eval_eq (D := D) y₂ b₀
  have hcard : (Fintype.card (D → B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [pB] at *
  linear_combination h12 - pB * h1 - pB * h2 + pB ^ 2 * inv_mul_cancel₀ hcard
private lemma avg_centered_ite_sq_le (y : D) (b₀ : B) : ((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D →
    B, ((if f y = b₀ then (1 : ℝ) else 0) - (Fintype.card B : ℝ)⁻¹) ^ 2 ≤ (Fintype.card B : ℝ)⁻¹ :=
    by
  set pB : ℝ := (Fintype.card B : ℝ)⁻¹
  have hexp : ∀ f : D → B, ((if f y = b₀ then (1 : ℝ) else 0) - pB) ^ 2 = (1 - 2 * pB) * (if f y =
      b₀ then (1 : ℝ) else 0) + pB ^ 2 := fun f ↦ by
    by_cases h : f y = b₀ <;> simp [h]; ring
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  have h1 := avg_ite_eval_eq (D := D) y b₀
  have hcard : (Fintype.card (D → B) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hval : ((Fintype.card (D → B) : ℝ)⁻¹) * ((1 - 2 * pB) * ∑ f : D → B, (if f y = b₀ then (1 :
      ℝ) else 0) + (Fintype.card (D → B) : ℝ) * pB ^ 2) = pB - pB ^ 2 := by
    dsimp only [pB] at *; linear_combination (1 - 2 * pB) * h1 + pB ^ 2 * inv_mul_cancel₀ hcard
  rw [hval]; linarith [sq_nonneg pB]
/-- **Weighted indicator variance upper bound** (Eq. (18)). -/
theorem avg_sq_sum_weighted_centered_ite_le (S_set : Finset D) (w : D → ℝ) (b₀ : B) :
    ((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D → B, (∑ y ∈ S_set, w y * ((if f y = b₀ then (1 : ℝ)
    else 0) - (Fintype.card B : ℝ)⁻¹)) ^ 2 ≤ (Fintype.card B : ℝ)⁻¹ * ∑ y ∈ S_set, (w y) ^ 2 := by
  let I (f : D → B) (y : D) : ℝ := (if f y = b₀ then (1 : ℝ) else 0) - (Fintype.card B : ℝ)⁻¹
  have hsq : ∀ f : D → B, (∑ y ∈ S_set, w y * ((if f y = b₀ then (1 : ℝ) else 0) - (Fintype.card B
      : ℝ)⁻¹)) ^ 2 = ∑ y₁ ∈ S_set, ∑ y₂ ∈ S_set, (w y₁ * w y₂) * (I f y₁ * I f y₂) := fun f ↦ by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦ by dsimp only [I]; ring
  simp_rw [hsq]; rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ y₁ ∈ S_set, ((Fintype.card (D → B) : ℝ)⁻¹) *
        ∑ f : D → B, ∑ y₂ ∈ S_set, (w y₁ * w y₂) * (I f y₁ * I f y₂)
      = ∑ y₁ ∈ S_set, ∑ y₂ ∈ S_set, (w y₁ * w y₂) *
          (((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D → B, I f y₁ * I f y₂) := by
        refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card (D → B) : ℝ)⁻¹), mul_assoc]
    _ = ∑ y ∈ S_set, (w y) ^ 2 *
          (((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D → B, (I f y) ^ 2) := by
        refine Finset.sum_congr rfl fun y₁ hy₁ ↦ ?_
        rw [Finset.sum_eq_single y₁]
        · simp only [sq]
        · intro y₂ _ hy₂₁; rw [avg_centered_ite_mul_eq_zero hy₂₁.symm b₀, mul_zero]
        · intro hnot; exact False.elim (hnot hy₁)
    _ ≤ ∑ y ∈ S_set, (w y) ^ 2 * (Fintype.card B : ℝ)⁻¹ :=
        Finset.sum_le_sum fun y _ ↦
          mul_le_mul_of_nonneg_left (avg_centered_ite_sq_le y b₀) (sq_nonneg _)
    _ = (Fintype.card B : ℝ)⁻¹ * ∑ y ∈ S_set, (w y) ^ 2 := by rw [← Finset.sum_mul, mul_comm]
/-- **Cauchy–Schwarz / Jensen first-absolute-moment bound** (Eq. (17)). -/
theorem avg_abs_sum_weighted_centered_ite_le (S_set : Finset D) (w : D → ℝ) (b₀ : B) :
    ((Fintype.card (D → B) : ℝ)⁻¹) * ∑ f : D → B,
          |∑ y ∈ S_set, w y * ((if f y = b₀ then (1 : ℝ) else 0) - (Fintype.card B : ℝ)⁻¹)| ≤
      Real.sqrt ((Fintype.card B : ℝ)⁻¹ * ∑ y ∈ S_set, (w y) ^ 2) := by
  let Z (f : D → B) : ℝ := ∑ y ∈ S_set, w y * ((if f y = b₀ then (1 : ℝ) else 0) - (Fintype.card B
    : ℝ)⁻¹)
  let N : ℝ := (Fintype.card (D → B) : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  refine Real.le_sqrt_of_sq_le ?_
  have hcs : (∑ f : D → B, (1 : ℝ) * |Z f|) ^ 2 ≤ (∑ _f : D → B, (1 : ℝ) ^ 2) * ∑ f : D → B, |Z f|
    ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ ↦ (1 : ℝ)) (fun f ↦ |Z f|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs]
    at hcs
  have hdiv : (N⁻¹ * ∑ f : D → B, |Z f|) ^ 2 ≤ N⁻¹ * ∑ f : D → B, (Z f) ^ 2 := by
    calc (N⁻¹ * ∑ f : D → B, |Z f|) ^ 2
        = (N⁻¹) ^ 2 * (∑ f : D → B, |Z f|) ^ 2 := by ring
      _ ≤ (N⁻¹) ^ 2 * (N * ∑ f : D → B, (Z f) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = N⁻¹ * ∑ f : D → B, (Z f) ^ 2 := by have := hN_pos.ne'; field_simp
  exact hdiv.trans (avg_sq_sum_weighted_centered_ite_le S_set w b₀)
end UniformFunctionMoments
section ReliabilityAndSecrecyBounds
variable {L Y M S : Type*} {X : L → Type*}
/-- **Expected sequence decoding error upper bound over uniform random binnings**
(Section IV-B, Eqs. (4), (8), and (20)). -/
theorem avg_seqDecodingErrorProb_le [DecidableEq L] [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)] [∀ l,
    MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] [Fintype M] [DecidableEq M]
    [Nonempty M] (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (A : Finset L) : ((Fintype.card
    ((Fin n → Y) → M) : ℝ)⁻¹) * ∑ g : (Fin n → Y) → M, seqDecodingErrorProb p n ε A g ≤
    atypicalProb (dmsCoalitionDealerPMF p A) n ε + (Fintype.card M : ℝ)⁻¹ * Real.exp ((n : ℝ) *
    (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)) := by
  let pAY := dmsCoalitionDealerPMF p A; let P := PMF.pi (fun _ : Fin n ↦ pAY)
  have hpoint : ∀ (g : (Fin n → Y) → M) (z : Fin n → ((∀ l : A, X l.1) × Y)), (if decodeSeq p n ε A
      g (fun i ↦ (z i).1) (g (fun i ↦ (z i).2)) ≠ some (fun i ↦ (z i).2) then (1 : ℝ) else 0) ≤ (if
      z ∈ (typicalSet pAY n ε)ᶜ then (1 : ℝ) else 0) + ∑ yhat ∈ (condTypicalSet pAY n ε (fun i ↦ (z
      i).1)).erase (fun i ↦ (z i).2), (if g yhat = g (fun i ↦ (z i).2) then (1 : ℝ) else 0) := fun
      g z ↦ by
    have hsum_nn : 0 ≤
        ∑ yhat ∈ (condTypicalSet pAY n ε (fun i ↦ (z i).1)).erase (fun i ↦ (z i).2),
          (if g yhat = g (fun i ↦ (z i).2) then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith
    have hite_nn : 0 ≤ (if z ∈ (typicalSet pAY n ε)ᶜ then (1 : ℝ) else 0) := by
      split_ifs <;> linarith
    split_ifs with hdec htyp
    · linarith
    · rw [Finset.mem_compl, not_not] at htyp
      rcases (decodeSeq_ne_some_iff (p := p) (n := n) (ε := ε) (A := A) (g := g) (xA := fun i ↦ (z
        i).1) (y := fun i ↦ (z i).2)).mp hdec with hnot | ⟨yhat, hyhat, hgy⟩
      · exact False.elim (hnot htyp)
      · rw [zero_add]
        calc (1 : ℝ)
            = if g yhat = g (fun i ↦ (z i).2) then (1 : ℝ) else 0 := by simp [hgy]
          _ ≤ ∑ y' ∈ (condTypicalSet pAY n ε (fun i ↦ (z i).1)).erase (fun i ↦ (z i).2),
                (if g y' = g (fun i ↦ (z i).2) then (1 : ℝ) else 0) :=
              Finset.single_le_sum
                (f := fun y' ↦ if g y' = g (fun i ↦ (z i).2) then (1 : ℝ) else 0)
                (fun _ _ ↦ by split_ifs <;> linarith) hyhat
    · linarith
    · linarith
  simp_rw [seqDecodingErrorProb_def]; rw [Finset.sum_comm, Finset.mul_sum]
  calc ∑ z : Fin n → ((∀ l : A, X l.1) × Y),
        ((Fintype.card ((Fin n → Y) → M) : ℝ)⁻¹) *
          ∑ g : (Fin n → Y) → M,
            (P z).toReal *
              (if decodeSeq p n ε A g (fun i ↦ (z i).1) (g (fun i ↦ (z i).2)) ≠
                  some (fun i ↦ (z i).2) then 1 else 0)
      ≤ ∑ z : Fin n → ((∀ l : A, X l.1) × Y),
          (P z).toReal *
            ((if z ∈ (typicalSet pAY n ε)ᶜ then (1 : ℝ) else 0) +
              ∑ _yhat ∈ (condTypicalSet pAY n ε (fun i ↦ (z i).1)).erase (fun i ↦ (z i).2),
                (Fintype.card M : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card ((Fin n → Y) → M) : ℝ)⁻¹) (P
          z).toReal, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ ↦ hpoint g z) (by
          positivity)).trans_eq ?_
        have hcard_ne : (Fintype.card ((Fin n → Y) → M) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
          Fintype.card_ne_zero
        rw [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          inv_mul_cancel_left₀ hcard_ne, Finset.sum_comm, Finset.mul_sum]
        exact congrArg (_ + ·) (Finset.sum_congr rfl fun yhat hyhat ↦ avg_ite_collision_eq
          (Finset.mem_erase.mp hyhat).1)
    _ ≤ atypicalProb pAY n ε +
          (Fintype.card M : ℝ)⁻¹ *
            Real.exp ((n : ℝ) * (dmsCondEntropy p A + typicalityDelta pAY ε)) := by
        simp_rw [mul_add (P _).toReal, Finset.sum_add_distrib]
        have h1 : (∑ z : Fin n → ((∀ l : A, X l.1) × Y), (P z).toReal * (if z ∈ (typicalSet pAY n
            ε)ᶜ then (1 : ℝ) else 0)) = atypicalProb pAY n ε := by
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_mem, Finset.univ_inter, atypicalProb_def]
        have h2 : (∑ z : Fin n → ((∀ l : A, X l.1) × Y), (P z).toReal * ∑ _yhat ∈ (condTypicalSet
            pAY n ε (fun i ↦ (z i).1)).erase (fun i ↦ (z i).2), (Fintype.card M : ℝ)⁻¹) ≤
            (Fintype.card M : ℝ)⁻¹ * Real.exp ((n : ℝ) * (dmsCondEntropy p A + typicalityDelta pAY
            ε)) := by
          calc ∑ z : Fin n → ((∀ l : A, X l.1) × Y),
                (P z).toReal *
                  ∑ _yhat ∈ (condTypicalSet pAY n ε (fun i ↦ (z i).1)).erase (fun i ↦ (z i).2),
                    (Fintype.card M : ℝ)⁻¹
              ≤ ∑ z : Fin n → ((∀ l : A, X l.1) × Y),
                  (P z).toReal *
                    ((Fintype.card M : ℝ)⁻¹ *
                      Real.exp ((n : ℝ) * (dmsCondEntropy p A + typicalityDelta pAY ε))) := by
                refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_
                  ENNReal.toReal_nonneg
                rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                have herase : (((condTypicalSet pAY n ε (fun i ↦ (z i).1)).erase (fun i ↦ (z
                  i).2)).card : ℝ) ≤ ((condTypicalSet pAY n ε (fun i ↦ (z i).1)).card : ℝ) :=
                  Nat.cast_le.mpr Finset.card_erase_le
                have hcard := card_condTypicalSet_le_exp pAY n ε (fun i ↦ (z i).1)
                rw [pmfShannonEntropyReal_dmsCoalitionDealerPMF_sub_fst p A] at hcard
                exact herase.trans hcard
            _ = (Fintype.card M : ℝ)⁻¹ *
                  Real.exp ((n : ℝ) * (dmsCondEntropy p A + typicalityDelta pAY ε)) := by
                rw [← Finset.sum_mul, P.sum_toReal_eq_one, one_mul]
        exact add_le_add (le_of_eq h1) h2
/-- Induced joint distribution $p_{M S X_{\mathcal{U}}^n}$ under `dmsBlockPMF p n`. -/
def jointMSU (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset L) (g : (Fin n → Y) → M) (h : (Fin
  n → Y) → S) : PMF ((M × S) × (Fin n → ∀ l : U, X l.1)) := (dmsBlockPMF p n).map fun ω ↦ ((g
  (dmsBlockDealerRV n ω), h (dmsBlockDealerRV n ω)), dmsBlockCoalitionRV n U ω)
/-- Definitional unfolding of `jointMSU`. -/
lemma jointMSU_def (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset L) (g : (Fin n → Y) → M) (h :
    (Fin n → Y) → S) : jointMSU p n U g h = (dmsBlockPMF p n).map fun ω ↦ ((g (dmsBlockDealerRV n
    ω), h (dmsBlockDealerRV n ω)), dmsBlockCoalitionRV n U ω) := by rfl
/-- Second marginal of `jointMSU p n U g h` is `(dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)`. -/
@[simp, grind =] theorem jointMSU_map_snd (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset L) (g
    : (Fin n → Y) → M) (h : (Fin n → Y) → S) : (jointMSU p n U g h).map Prod.snd = (dmsBlockPMF p
    n).map (dmsBlockCoalitionRV n U) := by
  rw [jointMSU_def, PMF.map_comp]; rfl
private lemma toReal_dmsBlockPMF_map_coalitionRV (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset
    L) (xU : Fin n → ∀ l : U, X l.1) : (((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))
    xU).toReal = (PMF.pi (fun _ : Fin n ↦ (dmsCoalitionDealerPMF p U).map Prod.fst) xU).toReal :=
    by
  have h1 : (dmsBlockPMF p n).map (dmsBlockCoalitionRV n U) = PMF.pi (fun _ : Fin n ↦ p.map
    (dmsCoalitionRV U)) := by
    rw [dmsBlockPMF_def, dmsBlockCoalitionRV_def]
    simpa [dmsCoalitionRV_def] using pmf_pi_const_map p (dmsCoalitionRV U) n
  have h2 : (dmsCoalitionDealerPMF p U).map Prod.fst = p.map (dmsCoalitionRV U) := by
    rw [dmsCoalitionDealerPMF_def, PMF.map_comp]; rfl
  rw [h1, h2]
private lemma toReal_jointMSU_apply [Fintype Y] [∀ l, Finite (X l)] [DecidableEq M] [DecidableEq S]
    (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset L) (g : (Fin n → Y) → M) (h : (Fin n → Y) →
    S) (ms : M × S) (xU : Fin n → ∀ l : U, X l.1) : (jointMSU p n U g h (ms, xU)).toReal = ∑ y :
    Fin n → Y, (PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p U) (fun i ↦ (xU i, y i))).toReal *
    (if (g y, h y) = ms then (1 : ℝ) else 0) := by
  classical
  let _ : ∀ l, Fintype (X l) := fun l ↦ Fintype.ofFinite (X l)
  let φ : (Fin n → ((∀ l : U, X l.1) × Y)) → (M × S) × (Fin n → ∀ l : U, X l.1) := fun z ↦ ((g (fun
    i ↦ (z i).2), h (fun i ↦ (z i).2)), fun i ↦ (z i).1)
  have hfactor : jointMSU p n U g h = (PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p U)).map φ :=
      by
    rw [jointMSU_def, dmsBlockPMF_def, dmsBlockDealerRV_def, dmsBlockCoalitionRV_def,
      dmsCoalitionDealerPMF_def,
      ← pmf_pi_const_map p (fun ω ↦ (dmsCoalitionRV U ω, dmsDealerRV ω)) n, PMF.map_comp]
    congr 1
    funext ω
    simp [φ, dmsCoalitionRV_def]
  let P := PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p U)
  have hpmf : (jointMSU p n U g h (ms, xU)).toReal = ∑ z : Fin n → ((∀ l : U, X l.1) × Y), (P
      z).toReal * (if (g (fun i ↦ (z i).2), h (fun i ↦ (z i).2)) = ms ∧ (fun i ↦ (z i).1) = xU then
      (1 : ℝ) else 0) := by
    have hmap : jointMSU p n U g h (ms, xU) = ∑ z ∈ Finset.univ.filter (fun z ↦ φ z = (ms, xU)), P
        z := by
      rw [hfactor, PMF.map_apply, tsum_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : φ z = (ms, xU)
      · simp only [hz, ↓reduceIte]; rfl
      · have hz' : ¬ (ms, xU) = φ z := fun h ↦ hz h.symm
        simp only [hz, hz', ↓reduceIte]
    rw [hmap, ENNReal.toReal_sum fun z _ ↦ P.apply_ne_top z, Finset.sum_filter]
    exact Finset.sum_congr rfl fun z _ ↦ by
      dsimp only [φ]; simp only [Prod.mk.injEq]; split_ifs <;> ring
  rw [hpmf]
  let e : (Fin n → ((∀ l : U, X l.1) × Y)) ≃ (Fin n → ∀ l : U, X l.1) × (Fin n → Y) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  refine (e.sum_comp (fun p : (Fin n → ∀ l : U, X l.1) × (Fin n → Y) ↦ (P (fun i ↦ (p.1 i, p.2
    i))).toReal * (if (g p.2, h p.2) = ms ∧ p.1 = xU then (1 : ℝ) else 0))).trans ?_
  rw [Fintype.sum_prod_type]; dsimp only; rw [Finset.sum_eq_single xU]
  · exact Finset.sum_congr rfl fun y _ ↦ by simp only [and_true]; rfl
  · intro xU' _ hne; exact Finset.sum_eq_zero fun y _ ↦ by simp [hne]
  · intro hxU; exact False.elim (hxU (Finset.mem_univ xU))
/-- **Expected joint distribution equals uniform message/secret times marginal**
(Eq. (12), Section IV-C, lines 476–496). -/
theorem avg_jointMSU_toReal_eq [Fintype Y] [DecidableEq Y] [∀ l, Finite (X l)] [Fintype M]
    [Nonempty M] [Fintype S] [Nonempty S] (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (U : Finset L)
    (ms : M × S) (xU : Fin n → ∀ l : U, X l.1) :
    ((Fintype.card (((Fin n → Y) → M) × ((Fin n → Y) → S)) : ℝ)⁻¹) *
      ∑ gh : ((Fin n → Y) → M) × ((Fin n → Y) → S), (jointMSU p n U gh.1 gh.2 (ms, xU)).toReal =
      ((PMF.uniformFintype (M × S)).prod
        ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)) (ms, xU)).toReal := by
  classical
  let e : ((Fin n → Y) → M × S) ≃ ((Fin n → Y) → M) × ((Fin n → Y) → S) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have hcard : (Fintype.card (((Fin n → Y) → M) × ((Fin n → Y) → S)) : ℝ) = (Fintype.card ((Fin n →
      Y) → M × S) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).symm
  rw [hcard]; simp_rw [toReal_jointMSU_apply]
  have hsum : (∑ gh : ((Fin n → Y) → M) × ((Fin n → Y) → S), ∑ y : Fin n → Y, (PMF.pi (fun _ : Fin
    n ↦ dmsCoalitionDealerPMF p U) (fun i ↦ (xU i, y i))).toReal * (if (gh.1 y, gh.2 y) = ms then
    (1 : ℝ) else 0)) = ∑ f : (Fin n → Y) → M × S, ∑ y : Fin n → Y, (PMF.pi (fun _ : Fin n ↦
    dmsCoalitionDealerPMF p U) (fun i ↦ (xU i, y i))).toReal * (if f y = ms then (1 : ℝ) else 0) :=
    (e.sum_comp (fun gh : ((Fin n → Y) → M) × ((Fin n → Y) → S) ↦ ∑ y : Fin n → Y, (PMF.pi (fun _ :
    Fin n ↦ dmsCoalitionDealerPMF p U) (fun i ↦ (xU i, y i))).toReal * (if (gh.1 y, gh.2 y) = ms
    then (1 : ℝ) else 0))).symm
  rw [hsum, Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ y : Fin n → Y, ((Fintype.card ((Fin n → Y) → M × S) : ℝ)⁻¹) * ∑ f : (Fin n → Y) →
      M × S, (PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p U) (fun i ↦ (xU i, y i))).toReal *
      (if f y = ms then (1 : ℝ) else 0) = (PMF.pi (fun _ : Fin n ↦ dmsCoalitionDealerPMF p U) (fun
      i ↦ (xU i, y i))).toReal * (Fintype.card (M × S) : ℝ)⁻¹ := fun y ↦ by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((Fintype.card ((Fin n → Y) → M × S) : ℝ)⁻¹),
      mul_assoc, avg_ite_eval_eq (D := Fin n → Y) y ms]
  simp_rw [hterm, ← Finset.sum_mul, sum_toReal_pi_const_snd_eq, ←
    toReal_dmsBlockPMF_map_coalitionRV, toReal_pmf_prod_apply, PMF.uniformFintype_apply,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_comm]
/-- **Expected secrecy variational distance upper bound over uniform random binnings**
(Section IV-C, Eq. (21), lines 498–790). -/
theorem avg_pmfVariationalDist_jointMSU_le [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] [Fintype M] [Nonempty M]
    [Fintype S] [Nonempty S] (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ) (U : Finset L) :
    ((Fintype.card (((Fin n → Y) → M) × ((Fin n → Y) → S)) : ℝ)⁻¹) *
      ∑ gh : ((Fin n → Y) → M) × ((Fin n → Y) → S),
        pmfVariationalDist (jointMSU p n U gh.1 gh.2)
          ((PMF.uniformFintype (M × S)).prod
            ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) ≤
      Real.sqrt ((Fintype.card M : ℝ) * (Fintype.card S : ℝ) *
        Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
          3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))) +
      2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε := by
  classical
  let pUY := dmsCoalitionDealerPMF p U; let P := PMF.pi (fun _ : Fin n ↦ pUY)
  let pB : ℝ := (Fintype.card (M × S) : ℝ)⁻¹
  let e : ((Fin n → Y) → M × S) ≃ ((Fin n → Y) → M) × ((Fin n → Y) → S) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have hcard : (Fintype.card (((Fin n → Y) → M) × ((Fin n → Y) → S)) : ℝ) = (Fintype.card ((Fin n →
      Y) → M × S) : ℝ) := by
    exact_mod_cast (Fintype.card_congr e).symm
  rw [hcard, ← e.sum_comp (fun gh : ((Fin n → Y) → M) × ((Fin n → Y) → S) ↦
    pmfVariationalDist (jointMSU p n U gh.1 gh.2)
      ((PMF.uniformFintype (M × S)).prod ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))))]
  let T₁ (f : (Fin n → Y) → M × S) (ms : M × S) (xU : Fin n → ∀ l : U, X l.1) : ℝ := ∑ y ∈
    condTypicalSet pUY n ε xU, (P (fun i ↦ (xU i, y i))).toReal * ((if f y = ms then (1 : ℝ) else
    0) - pB)
  let T₂ (f : (Fin n → Y) → M × S) (ms : M × S) (xU : Fin n → ∀ l : U, X l.1) : ℝ := ∑ y ∈
    (condTypicalSet pUY n ε xU)ᶜ, (P (fun i ↦ (xU i, y i))).toReal * ((if f y = ms then (1 : ℝ)
    else 0) - pB)
  have hsplit : ∀ f : (Fin n → Y) → M × S,
      pmfVariationalDist (jointMSU p n U (e f).1 (e f).2)
        ((PMF.uniformFintype (M × S)).prod ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) ≤
      (∑ ms : M × S, ∑ xU : Fin n → ∀ l : U, X l.1, |T₁ f ms xU|) +
      (∑ ms : M × S, ∑ xU : Fin n → ∀ l : U, X l.1, |T₂ f ms xU|) := fun f ↦ by
    rw [pmfVariationalDist_def, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ms _ ↦ ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun xU _ ↦ ?_
    have hdiff : (jointMSU p n U (e f).1 (e f).2 (ms, xU)).toReal -
        ((PMF.uniformFintype (M × S)).prod
          ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)) (ms, xU)).toReal =
        T₁ f ms xU + T₂ f ms xU := by
      rw [toReal_jointMSU_apply, toReal_pmf_prod_apply, PMF.uniformFintype_apply,
        ENNReal.toReal_inv, ENNReal.toReal_natCast, toReal_dmsBlockPMF_map_coalitionRV, ←
        sum_toReal_pi_const_snd_eq, mul_comm pB, Finset.sum_mul, ← Finset.sum_sub_distrib]
      have hterm : ∀ y : Fin n → Y, (P (fun i ↦ (xU i, y i))).toReal * (if ((e f).1 y, (e f).2 y) =
          ms then (1 : ℝ) else 0) - (P (fun i ↦ (xU i, y i))).toReal * pB = (P (fun i ↦ (xU i, y
          i))).toReal * ((if f y = ms then (1 : ℝ) else 0) - pB) := fun y ↦ by
        have hy : ((e f).1 y, (e f).2 y) = f y := Prod.mk.eta; rw [hy]; ring
      rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
      exact (Finset.sum_add_sum_compl (condTypicalSet pUY n ε xU) _).symm
    rw [hdiff]; exact abs_add_le _ _
  have hT₁_bound : ((Fintype.card ((Fin n → Y) → M × S) : ℝ)⁻¹) * ∑ f : (Fin n → Y) → M × S, ∑ ms :
      M × S, ∑ xU : Fin n → ∀ l : U, X l.1, |T₁ f ms xU| ≤ Real.sqrt ((Fintype.card M : ℝ) *
      (Fintype.card S : ℝ) * Real.exp (-(n : ℝ) * (dmsCondEntropy p U - 3 * typicalityDelta pUY
      ε))) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    set E := Real.exp (-(n : ℝ) * (dmsCondEntropy p U - 3 * typicalityDelta pUY ε))
    calc ∑ ms : M × S, ((Fintype.card ((Fin n → Y) → M × S) : ℝ)⁻¹) *
          ∑ f : (Fin n → Y) → M × S, ∑ xU : Fin n → ∀ l : U, X l.1, |T₁ f ms xU|
        = ∑ ms : M × S, ∑ xU : Fin n → ∀ l : U, X l.1,
            ((Fintype.card ((Fin n → Y) → M × S) : ℝ)⁻¹) *
              ∑ f : (Fin n → Y) → M × S, |T₁ f ms xU| :=
          Finset.sum_congr rfl fun ms _ ↦ by rw [Finset.sum_comm, Finset.mul_sum]
      _ ≤ ∑ _ms : M × S, ∑ xU : Fin n → ∀ l : U, X l.1,
            (PMF.pi (fun _ : Fin n ↦ pUY.map Prod.fst) xU).toReal * Real.sqrt (pB * E) := by
          refine Finset.sum_le_sum fun ms _ ↦ Finset.sum_le_sum fun xU _ ↦ ?_
          have hcs := avg_abs_sum_weighted_centered_ite_le (condTypicalSet pUY n ε xU) (fun y ↦ (P
            (fun i ↦ (xU i, y i))).toReal) ms
          have hsq := sum_sq_toReal_pi_const_condTypicalSet_le pUY n ε xU
          rw [pmfShannonEntropyReal_dmsCoalitionDealerPMF_sub_fst p U] at hsq
          refine hcs.trans ?_
          rw [← Real.sqrt_sq (ENNReal.toReal_nonneg (a := PMF.pi (fun _ ↦ pUY.map Prod.fst) xU)), ←
            Real.sqrt_mul (sq_nonneg _)]
          refine Real.sqrt_le_sqrt ?_
          calc pB * ∑ y ∈ condTypicalSet pUY n ε xU, ((P (fun i ↦ (xU i, y i))).toReal) ^ 2
              ≤ pB * (((PMF.pi (fun _ : Fin n ↦ pUY.map Prod.fst) xU).toReal) ^ 2 * E) :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
            _ = ((PMF.pi (fun _ : Fin n ↦ pUY.map Prod.fst) xU).toReal) ^ 2 * (pB * E) := by ring
      _ = Real.sqrt ((Fintype.card M : ℝ) * (Fintype.card S : ℝ) * E) := by
          simp only [← Finset.sum_mul, (PMF.pi (fun _ : Fin n ↦ pUY.map
            Prod.fst)).sum_toReal_eq_one, one_mul, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul]
          have hMS_pos : 0 < (Fintype.card (M × S) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
          rw [← Real.sqrt_sq hMS_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
          congr 1; dsimp only [pB]; rw [Fintype.card_prod, Nat.cast_mul]
          have hMS_ne : (Fintype.card M : ℝ) * (Fintype.card S : ℝ) ≠ 0 := by
            rw [← Nat.cast_mul, ← Fintype.card_prod]; exact hMS_pos.ne'
          field_simp
  have hT₂_point : ∀ f : (Fin n → Y) → M × S, (∑ ms : M × S, ∑ xU : Fin n → ∀ l : U, X l.1, |T₂ f
      ms xU|) ≤ 2 * atypicalProb pUY n ε := fun f ↦ by
    rw [Finset.sum_comm]
    calc ∑ xU : Fin n → ∀ l : U, X l.1, ∑ ms : M × S, |T₂ f ms xU|
        ≤ ∑ xU : Fin n → ∀ l : U, X l.1,
            2 * ∑ y ∈ (condTypicalSet pUY n ε xU)ᶜ, (P (fun i ↦ (xU i, y i))).toReal := by
          refine Finset.sum_le_sum fun xU _ ↦ ?_
          calc ∑ ms : M × S, |T₂ f ms xU|
              ≤ ∑ ms : M × S, ∑ y ∈ (condTypicalSet pUY n ε xU)ᶜ,
                  (P (fun i ↦ (xU i, y i))).toReal *
                    ((if f y = ms then (1 : ℝ) else 0) + pB) :=
                Finset.sum_le_sum fun ms _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun y _ ↦ by
                    rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                    have hpB : 0 ≤ pB := by positivity
                    split_ifs <;> exact abs_le.mpr ⟨by linarith, by linarith⟩)
            _ = ∑ y ∈ (condTypicalSet pUY n ε xU)ᶜ,
                  (P (fun i ↦ (xU i, y i))).toReal *
                    ∑ ms : M × S, ((if f y = ms then (1 : ℝ) else 0) + pB) := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum ..).symm
            _ = 2 * ∑ y ∈ (condTypicalSet pUY n ε xU)ᶜ, (P (fun i ↦ (xU i, y i))).toReal := by
                have hsum_ms : ∀ y : Fin n → Y, ∑ ms : M × S, ((if f y = ms then (1 : ℝ) else 0) +
                    pB) = 2 := fun y ↦ by
                  have hMS_ne : (Fintype.card (M × S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
                    Fintype.card_ne_zero
                  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ,
                    ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, pB,
                    mul_inv_cancel₀ hMS_ne]
                  norm_num
                simp_rw [hsum_ms, ← Finset.sum_mul, mul_comm _ (2 : ℝ)]
      _ = 2 * atypicalProb pUY n ε := by
          rw [← Finset.mul_sum]; congr 1; rw [atypicalProb_def]
          let eZ : (Fin n → ((∀ l : U, X l.1) × Y)) ≃ (Fin n → ∀ l : U, X l.1) × (Fin n → Y) :=
            Equiv.arrowProdEquivProdArrow _ _ _
          have h1 : (∑ xU : Fin n → ∀ l : U, X l.1, ∑ y ∈ (condTypicalSet pUY n ε xU)ᶜ, (P (fun i ↦
            (xU i, y i))).toReal) = ∑ xU : Fin n → ∀ l : U, X l.1, ∑ y : Fin n → Y, if (fun i ↦ (xU
            i, y i)) ∈ (typicalSet pUY n ε)ᶜ then (P (fun i ↦ (xU i, y i))).toReal else 0 :=
            Finset.sum_congr rfl fun xU _ ↦ by
              rw [← Finset.univ_inter (condTypicalSet pUY n ε xU)ᶜ, ← Finset.sum_ite_mem]
              exact Finset.sum_congr rfl fun y _ ↦ by simp [mem_condTypicalSet_iff]
          rw [h1]
          refine (Fintype.sum_prod_type (fun p : (Fin n → ∀ l : U, X l.1) × (Fin n → Y) ↦ if (fun i
            ↦ (p.1 i, p.2 i)) ∈ (typicalSet pUY n ε)ᶜ then (P (fun i ↦ (p.1 i, p.2 i))).toReal else
            0)).symm.trans ?_
          refine (eZ.sum_comp (fun p : (Fin n → ∀ l : U, X l.1) × (Fin n → Y) ↦ if (fun i ↦ (p.1 i,
            p.2 i)) ∈ (typicalSet pUY n ε)ᶜ then (P (fun i ↦ (p.1 i, p.2 i))).toReal else
            0)).symm.trans ?_
          change (∑ z : Fin n → ((∀ l : U, X l.1) × Y), if z ∈ (typicalSet pUY n ε)ᶜ then (P
            z).toReal else 0) = _
          rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hT₂_bound : ((Fintype.card ((Fin n → Y) → M × S) : ℝ)⁻¹) * ∑ f : (Fin n → Y) → M × S, ∑ ms :
      M × S, ∑ xU : Fin n → ∀ l : U, X l.1, |T₂ f ms xU| ≤ 2 * atypicalProb pUY n ε := by
    have hcard_ne : (Fintype.card ((Fin n → Y) → M × S) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
      Fintype.card_ne_zero
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hT₂_point f) (by
      positivity)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hcard_ne]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun f _ ↦ hsplit f) (by positivity)).trans
    ?_
  rw [Finset.sum_add_distrib, mul_add]; linarith
end ReliabilityAndSecrecyBounds
/-! ### 4. Quantized $b$-Piece Ensemble `BinningConfig` and Existence of Good Strategies -/
section BinningEnsembleAndExistence
variable {L Y : Type*} {X : L → Type*}
/-- Quantized $b$-piece random binning ensemble (Section IV-A, lines 214–228). -/
abbrev BinningConfig (Y : Type*) (n b M_eps S_eps : ℕ) : Type _ := (Fin b → (Fin n → Y) → Fin
  M_eps) × (Fin b → (Fin n → Y) → Fin S_eps)
/-- Prefix message map taking the first $k \le b$ message binnings (Section IV-A). -/
def binningMsgPrefix {n b M_eps : ℕ} (g : Fin b → (Fin n → Y) → Fin M_eps) {k : ℕ} (hk : k ≤ b) (y
  : Fin n → Y) : Fin k → Fin M_eps := fun i ↦ g (Fin.castLE hk i) y
/-- Definitional unfolding of `binningMsgPrefix`. -/
lemma binningMsgPrefix_def {n b M_eps : ℕ} (g : Fin b → (Fin n → Y) → Fin M_eps) {k : ℕ} (hk : k ≤
    b) : binningMsgPrefix g hk = fun y (i : Fin k) ↦ g (Fin.castLE hk i) y := by rfl
/-- Prefix secret map taking the first $\sigma \le b$ secret binnings (Section IV-A). -/
abbrev binningSecretPrefix {n b S_eps : ℕ} (h : Fin b → (Fin n → Y) → Fin S_eps) {σ : ℕ} (hσ : σ ≤
  b) (y : Fin n → Y) : Fin σ → Fin S_eps := binningMsgPrefix h hσ y
/-- Definitional unfolding of `binningSecretPrefix`. -/
lemma binningSecretPrefix_def {n b S_eps : ℕ} (h : Fin b → (Fin n → Y) → Fin S_eps) {σ : ℕ} (hσ : σ
    ≤ b) : binningSecretPrefix h hσ = fun y (j : Fin σ) ↦ h (Fin.castLE hσ j) y := by rfl
private def prefixProjectionEquiv (D B : Type*) {b k : ℕ} (hk : k ≤ b) : (Fin b → D → B) ≃ ((D →
    Fin k → B) × ({i : Fin b // ¬ i.val < k} → D → B)) :=
  let eSub : {i : Fin b // i.val < k} ≃ Fin k :=
    ⟨fun i ↦ ⟨i.1.val, i.2⟩, fun j ↦ ⟨Fin.castLE hk j, j.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  (Equiv.piEquivPiSubtypeProd (fun i : Fin b ↦ i.val < k) (fun _ ↦ D → B)).trans
    (Equiv.prodCongrLeft fun _ ↦ (Equiv.piCongrLeft (fun _ : Fin k ↦ D → B) eSub).trans
      (Equiv.piComm (fun _ _ ↦ B)))
private lemma avg_fst_eq {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂] [Nonempty α₂] (f : α₁ → ℝ) :
    ((Fintype.card (α₁ × α₂) : ℝ)⁻¹) * ∑ p : α₁ × α₂, f p.1 = ((Fintype.card α₁ : ℝ)⁻¹) * ∑ a : α₁,
    f a := by
  have h2 : (Fintype.card α₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  rw [mul_inv, mul_assoc, inv_mul_cancel_left₀ h2]
private lemma avg_prefix_eq [Fintype Y] [DecidableEq Y] {n b M_eps k : ℕ} [NeZero M_eps] (hk : k ≤
    b) (Φ : ((Fin n → Y) → (Fin k → Fin M_eps)) → ℝ) : ((Fintype.card (Fin b → (Fin n → Y) → Fin
    M_eps) : ℝ)⁻¹) * ∑ g : Fin b → (Fin n → Y) → Fin M_eps, Φ (binningMsgPrefix g hk) =
    ((Fintype.card ((Fin n → Y) → (Fin k → Fin M_eps)) : ℝ)⁻¹) * ∑ g' : (Fin n → Y) → (Fin k → Fin
    M_eps), Φ g' := by
  let e := prefixProjectionEquiv (Fin n → Y) (Fin M_eps) hk
  have hsum : (∑ g : Fin b → (Fin n → Y) → Fin M_eps, Φ (binningMsgPrefix g hk)) = _ :=
    e.sum_comp (fun p ↦ Φ p.1)
  rw [Fintype.card_congr e, hsum, avg_fst_eq]
private lemma avg_binningConfig_prefix_eq [Fintype Y] [DecidableEq Y] {n b M_eps S_eps k σ : ℕ}
    [NeZero M_eps] [NeZero S_eps] (hk : k ≤ b) (hσ : σ ≤ b) (Ψ : ((Fin n → Y) → (Fin k → Fin
    M_eps)) → ((Fin n → Y) → (Fin σ → Fin S_eps)) → ℝ) : ((Fintype.card (BinningConfig Y n b M_eps
    S_eps) : ℝ)⁻¹) * ∑ cfg : BinningConfig Y n b M_eps S_eps, Ψ (binningMsgPrefix cfg.1 hk)
    (binningSecretPrefix cfg.2 hσ) = ((Fintype.card (((Fin n → Y) → (Fin k → Fin M_eps)) × ((Fin n
    → Y) → (Fin σ → Fin S_eps))) : ℝ)⁻¹) * ∑ gh : ((Fin n → Y) → (Fin k → Fin M_eps)) × ((Fin n →
    Y) → (Fin σ → Fin S_eps)), Ψ gh.1 gh.2 := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, Finset.mul_sum]
  have hinner : ∀ g : Fin b → (Fin n → Y) → Fin M_eps, ((Fintype.card (Fin b → (Fin n → Y) → Fin
      M_eps) : ℝ)⁻¹ * (Fintype.card (Fin b → (Fin n → Y) → Fin S_eps) : ℝ)⁻¹) * ∑ h : Fin b → (Fin
      n → Y) → Fin S_eps, Ψ (binningMsgPrefix g hk) (binningSecretPrefix h hσ) = (Fintype.card (Fin
      b → (Fin n → Y) → Fin M_eps) : ℝ)⁻¹ * (((Fintype.card ((Fin n → Y) → (Fin σ → Fin S_eps)) :
      ℝ)⁻¹) * ∑ h' : (Fin n → Y) → (Fin σ → Fin S_eps), Ψ (binningMsgPrefix g hk) h') := fun g ↦ by
    rw [mul_assoc, avg_prefix_eq hσ (fun h' ↦ Ψ (binningMsgPrefix g hk) h')]
  rw [Finset.sum_congr rfl fun g _ ↦ hinner g, ← Finset.mul_sum, avg_prefix_eq hk (fun g' ↦
    ((Fintype.card ((Fin n → Y) → (Fin σ → Fin S_eps)) : ℝ)⁻¹) * ∑ h' : (Fin n → Y) → (Fin σ → Fin
    S_eps), Ψ g' h'), Fintype.card_prod, Nat.cast_mul, mul_inv, Fintype.sum_prod_type, ←
    Finset.mul_sum, ← mul_assoc]
/-- **Expected reliability bound on `BinningConfig`** (Section IV-B, lines 388–454). -/
theorem avg_binningConfig_seqDecodingErrorProb_le [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] (p : PMF (Y × (∀ l : L, X
    l))) (n : ℕ) (ε : ℝ) (A : Finset L) {b M_eps S_eps k : ℕ} [NeZero M_eps] [NeZero S_eps] (hk : k
    ≤ b) : ((Fintype.card (BinningConfig Y n b M_eps S_eps) : ℝ)⁻¹) * ∑ cfg : BinningConfig Y n b
    M_eps S_eps, seqDecodingErrorProb p n ε A (binningMsgPrefix cfg.1 hk) ≤ atypicalProb
    (dmsCoalitionDealerPMF p A) n ε + ((M_eps : ℝ) ^ k)⁻¹ * Real.exp ((n : ℝ) * (dmsCondEntropy p A
    + typicalityDelta (dmsCoalitionDealerPMF p A) ε)) := by
  rw [avg_binningConfig_prefix_eq (σ := 0) hk (Nat.zero_le b) (fun g' _ ↦ seqDecodingErrorProb p n
    ε A g'), avg_fst_eq]
  simpa [Fintype.card_pi, Fintype.card_fin] using avg_seqDecodingErrorProb_le (M := Fin k → Fin
    M_eps) p n ε A
/-- **Expected secrecy variational distance bound on `BinningConfig`**
(Section IV-C, lines 498–790). -/
theorem avg_binningConfig_pmfVariationalDist_jointMSU_le [DecidableEq L] [Fintype Y] [DecidableEq
    Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l, Fintype (X l)] [∀ l, DecidableEq (X
    l)] [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] (p : PMF (Y × (∀ l : L,
    X l))) (n : ℕ) (ε : ℝ) (U : Finset L) {b M_eps S_eps k σ : ℕ} [NeZero M_eps] [NeZero S_eps] (hk
    : k ≤ b) (hσ : σ ≤ b) : ((Fintype.card (BinningConfig Y n b M_eps S_eps) : ℝ)⁻¹) * ∑ cfg :
    BinningConfig Y n b M_eps S_eps, pmfVariationalDist (jointMSU p n U (binningMsgPrefix cfg.1 hk)
    (binningSecretPrefix cfg.2 hσ)) ((PMF.uniformFintype ((Fin k → Fin M_eps) × (Fin σ →
    Fin S_eps))).prod ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) ≤ Real.sqrt ((M_eps : ℝ) ^
    k * (S_eps : ℝ) ^ σ * Real.exp (-(n : ℝ) * (dmsCondEntropy p U - 3 * typicalityDelta
    (dmsCoalitionDealerPMF p U) ε))) + 2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε := by
  rw [avg_binningConfig_prefix_eq hk hσ (fun g' h' ↦ pmfVariationalDist (jointMSU p n U g' h')
    ((PMF.uniformFintype ((Fin k → Fin M_eps) × (Fin σ → Fin S_eps))).prod ((dmsBlockPMF p
    n).map (dmsBlockCoalitionRV n U))))]
  simpa [Fintype.card_pi, Fintype.card_fin] using avg_pmfVariationalDist_jointMSU_le (M := Fin k →
    Fin M_eps) (S := Fin σ → Fin S_eps) p n ε U
private lemma exists_le_of_avg_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f : Ω → ℝ} {B : ℝ} (h :
    ((Fintype.card Ω : ℝ)⁻¹) * ∑ ω : Ω, f ω ≤ B) : ∃ ω : Ω, f ω ≤ B := by
  by_contra! hgt
  have hpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card Ω : ℝ) * B < ∑ ω : Ω, f ω := by
    calc (Fintype.card Ω : ℝ) * B
        = ∑ _ω : Ω, B := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ < ∑ ω : Ω, f ω := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun ω _ ↦ hgt ω
  linarith [(inv_mul_le_iff₀ hpos).mp h]
/-- **Existence of a good quantized binning configuration**
(Eq. (22), Section IV-C, lines 791–910). -/
theorem exists_good_binningConfig [DecidableEq L] [Fintype Y] [DecidableEq Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)] [∀ l,
    MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] {T : ℕ} (p : PMF (Y × (∀ l : L, X
    l))) (aas : AdditiveAccessStructure L T) (n : ℕ) (ε : ℝ) {b M_eps S_eps : ℕ} [NeZero M_eps]
    [NeZero S_eps] (k σ : Fin T → ℕ) (hk : ∀ t : Fin T, k t ≤ b) (hσ : ∀ t : Fin T, σ t ≤ b) : ∃
    cfg : BinningConfig Y n b M_eps S_eps, (∑ t : Fin T, ((∑ A ∈ aas.auth t, seqDecodingErrorProb p
    n ε A (binningMsgPrefix cfg.1 (hk t))) + (∑ U ∈ aas.unauth t, pmfVariationalDist (jointMSU p n
    U (binningMsgPrefix cfg.1 (hk t)) (binningSecretPrefix cfg.2 (hσ t))) ((PMF.uniformFintype
    ((Fin (k t) → Fin M_eps) × (Fin (σ t) → Fin S_eps))).prod ((dmsBlockPMF p n).map
    (dmsBlockCoalitionRV n U)))))) ≤ ∑ t : Fin T, ((∑ A ∈ aas.auth t, (atypicalProb
    (dmsCoalitionDealerPMF p A) n ε + ((M_eps : ℝ) ^ (k t))⁻¹ * Real.exp ((n : ℝ) * (dmsCondEntropy
    p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) + (∑ U ∈ aas.unauth t, (Real.sqrt
    ((M_eps : ℝ) ^ (k t) * (S_eps : ℝ) ^ (σ t) * Real.exp (-(n : ℝ) * (dmsCondEntropy p U - 3 *
    typicalityDelta (dmsCoalitionDealerPMF p U) ε))) + 2 * atypicalProb (dmsCoalitionDealerPMF p U)
    n ε))) := by
  refine exists_le_of_avg_le ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s :=
    Finset.univ) (t := aas.unauth t), Finset.mul_sum]
  exact add_le_add (Finset.sum_le_sum fun A _ ↦ avg_binningConfig_seqDecodingErrorProb_le p n ε A
    (hk t)) (Finset.sum_le_sum fun U _ ↦ avg_binningConfig_pmfVariationalDist_jointMSU_le p n ε U
    (hk t) (hσ t))

/-- **Universal quantized binning configuration across all access structures and time steps**
(Section IV-A, line 255 and Section IV-C, lines 832–910 of Miller–Chou, arXiv:2601.09640v1):
there exists a single binning configuration `cfg : BinningConfig Y n b M_eps S_eps` chosen
a priori without knowing the AAS whose worst-case sum over all time steps `t : Fin T`,
authorized families `A_t`, and disjoint unauthorized families `U_t ⊆ 2^L \ A_t` satisfies the
expected reliability and secrecy variational distance bounds. -/
theorem exists_universal_binningConfig [Fintype L] [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {T : ℕ} (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ)
    {b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (k σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t U_t : Finset (Finset L), k A_t U_t ≤ b)
    (hσ : ∀ A_t U_t : Finset (Finset L), σ A_t U_t ≤ b) :
    ∃ cfg : BinningConfig Y n b M_eps S_eps,
      (∑ _t : Fin T, ∑ A_t : Finset (Finset L),
        ∑ U_t ∈ (Finset.univ \ A_t).powerset,
          ((∑ A ∈ A_t, seqDecodingErrorProb p n ε A
              (binningMsgPrefix cfg.1 (hk A_t U_t))) +
            (∑ U ∈ U_t, pmfVariationalDist
              (jointMSU p n U (binningMsgPrefix cfg.1 (hk A_t U_t))
                (binningSecretPrefix cfg.2 (hσ A_t U_t)))
              ((PMF.uniformFintype
                  ((Fin (k A_t U_t) → Fin M_eps) × (Fin (σ A_t U_t) → Fin S_eps))).prod
                ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))))) ≤
      ∑ _t : Fin T, ∑ A_t : Finset (Finset L),
        ∑ U_t ∈ (Finset.univ \ A_t).powerset,
          ((∑ A ∈ A_t, (atypicalProb (dmsCoalitionDealerPMF p A) n ε +
              ((M_eps : ℝ) ^ (k A_t U_t))⁻¹ * Real.exp ((n : ℝ) *
                (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) +
            (∑ U ∈ U_t, (Real.sqrt ((M_eps : ℝ) ^ (k A_t U_t) * (S_eps : ℝ) ^ (σ A_t U_t) *
              Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
                3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))) +
              2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε))) := by
  refine exists_le_of_avg_le ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun _ _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun A_t _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ \ A_t).powerset), Finset.mul_sum]
  refine Finset.sum_le_sum fun U_t _ ↦ ?_
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := U_t), Finset.mul_sum]
  exact add_le_add
    (Finset.sum_le_sum fun A _ ↦ avg_binningConfig_seqDecodingErrorProb_le p n ε A (hk A_t U_t))
    (Finset.sum_le_sum fun U _ ↦
      avg_binningConfig_pmfVariationalDist_jointMSU_le p n ε U (hk A_t U_t) (hσ A_t U_t))

/-- **Filtered universal quantized binning configuration across all access structures and time
steps** (Section IV-A, line 255 and Section IV-C, lines 832–910 of Miller–Chou, arXiv:2601.09640v1):
same universal bound as `exists_universal_binningConfig`, restricted on the secrecy sum to a
chosen active unauthorized subfamily `activeUnauth A_t U_t` (for instance
`if 0 < σ A_t U_t then U_t else ∅`, since $\sigma_t = 0$ yields a singleton secret with
identically zero secrecy leakage). -/
theorem exists_universal_binningConfig_active [Fintype L] [DecidableEq L]
    [Fintype Y] [DecidableEq Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {T : ℕ} (p : PMF (Y × (∀ l : L, X l))) (n : ℕ) (ε : ℝ)
    {b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (k σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t U_t : Finset (Finset L), k A_t U_t ≤ b)
    (hσ : ∀ A_t U_t : Finset (Finset L), σ A_t U_t ≤ b)
    (activeUnauth : Finset (Finset L) → Finset (Finset L) → Finset (Finset L)) :
    ∃ cfg : BinningConfig Y n b M_eps S_eps,
      (∑ _t : Fin T, ∑ A_t : Finset (Finset L),
        ∑ U_t ∈ (Finset.univ \ A_t).powerset,
          ((∑ A ∈ A_t, seqDecodingErrorProb p n ε A
              (binningMsgPrefix cfg.1 (hk A_t U_t))) +
            (∑ U ∈ activeUnauth A_t U_t, pmfVariationalDist
              (jointMSU p n U (binningMsgPrefix cfg.1 (hk A_t U_t))
                (binningSecretPrefix cfg.2 (hσ A_t U_t)))
              ((PMF.uniformFintype
                  ((Fin (k A_t U_t) → Fin M_eps) × (Fin (σ A_t U_t) → Fin S_eps))).prod
                ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))))) ≤
      ∑ _t : Fin T, ∑ A_t : Finset (Finset L),
        ∑ U_t ∈ (Finset.univ \ A_t).powerset,
          ((∑ A ∈ A_t, (atypicalProb (dmsCoalitionDealerPMF p A) n ε +
              ((M_eps : ℝ) ^ (k A_t U_t))⁻¹ * Real.exp ((n : ℝ) *
                (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) +
            (∑ U ∈ activeUnauth A_t U_t, (Real.sqrt ((M_eps : ℝ) ^ (k A_t U_t) *
              (S_eps : ℝ) ^ (σ A_t U_t) *
              Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
                3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))) +
              2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε))) := by
  refine exists_le_of_avg_le ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun _ _ ↦ ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun A_t _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ \ A_t).powerset), Finset.mul_sum]
  refine Finset.sum_le_sum fun U_t _ ↦ ?_
  rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum,
    Finset.sum_comm (s := Finset.univ) (t := activeUnauth A_t U_t), Finset.mul_sum]
  exact add_le_add
    (Finset.sum_le_sum fun A _ ↦ avg_binningConfig_seqDecodingErrorProb_le p n ε A (hk A_t U_t))
    (Finset.sum_le_sum fun U _ ↦
      avg_binningConfig_pmfVariationalDist_jointMSU_le p n ε U (hk A_t U_t) (hσ A_t U_t))

section StrategyEncodings
variable [DecidableEq L] [Fintype Y] [DecidableEq Y]
  [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
/-- Direct-encoding `AASStrategy L T Y X n` built from step encoders `g` and `h`
with joint-typicality decoding `decodeSecret` (Section IV-A, lines 233–254). -/
@[expose] def strategyOfEncodings {T n : ℕ}
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ) (keyCard msgCard : Fin T → ℕ)
    [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)] (g : ∀ t : Fin T, (Fin n → Y) → Fin
  (msgCard t)) (h : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)) : AASStrategy L T Y X n :=
  AASStrategy.ofDirectEncoding keyCard msgCard (fun t ↦ NeZero.pos (keyCard t)) (fun t ↦ NeZero.pos
  (msgCard t)) (fun t y _ _ ↦ h t y) (fun t y _ _ ↦ g t y) (fun t A xA mHist ↦ decodeSecret p n ε A
  (fun y (i : {i : Fin T // i ≤ t}) ↦ g i.1 y) (h t) xA mHist)
@[simp, grind =] lemma strategyOfEncodings_keyCard {T n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)] (g : ∀ t :
    Fin T, (Fin n → Y) → Fin (msgCard t)) (h : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)) :
    (strategyOfEncodings (X := X) p ε keyCard msgCard g h).keyCard = keyCard := by rfl
@[simp, grind =] lemma strategyOfEncodings_msgCard {T n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)] (g : ∀ t :
    Fin T, (Fin n → Y) → Fin (msgCard t)) (h : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)) :
    (strategyOfEncodings (X := X) p ε keyCard msgCard g h).msgCard = msgCard := by rfl
/-- Pointwise evaluation of `secretRV` for `strategyOfEncodings`. -/
lemma strategyOfEncodings_secretRV {T n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (ε :
    ℝ) (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)] (g : ∀ t :
    Fin T, (Fin n → Y) → Fin (msgCard t)) (h : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)) (aas :
    AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    (strategyOfEncodings (X := X) p ε keyCard msgCard g h).secretRV aas t ω = h t (dmsBlockDealerRV
    n ω) := by
  ext; simp [strategyOfEncodings]
@[simp, grind =] lemma strategyOfEncodings_msgHistoryRV {T n : ℕ} (p : PMF (Y × (∀ l : L, X l))) (ε
    : ℝ) (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero (msgCard t)] (g : ∀ t
    : Fin T, (Fin n → Y) → Fin (msgCard t)) (h : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)) (aas :
    AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    (strategyOfEncodings (X := X) p ε keyCard msgCard g h).msgHistoryRV aas t ω = fun i : {i : Fin
    T // i ≤ t} ↦ g i.1 (dmsBlockDealerRV n ω) := by
  ext i; simp [strategyOfEncodings]
/-- For `strategyOfEncodings`, `decodingErrorProb` is bounded by `seqDecodingErrorProb`. -/
theorem decodingErrorProb_strategyOfEncodings_le [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] {T n : ℕ} (p : PMF (Y × (∀ l
    : L, X l))) (ε : ℝ) (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard t)] [∀ t, NeZero
    (msgCard t)] (g : ∀ t : Fin T, (Fin n → Y) → Fin (msgCard t)) (h : ∀ t : Fin T, (Fin n → Y) →
    Fin (keyCard t)) (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    decodingErrorProb p (strategyOfEncodings p ε keyCard msgCard g h) aas t A ≤
    seqDecodingErrorProb p n ε A (fun y (i : {i : Fin T // i ≤ t}) ↦ g i.1 y) := by
  rw [decodingErrorProb_def p _ aas t A]
  simp only [AASStrategy.decodedSecretRV_apply, strategyOfEncodings_msgHistoryRV,
    strategyOfEncodings_secretRV]
  exact secretDecodingErrorProb_le_seqDecodingErrorProb p n ε A (fun y (i : {i : Fin T // i ≤ t}) ↦
    g i.1 y) (h t)
private lemma avg_stepEncodings_eq {T n : ℕ} (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero (keyCard
    t)] [∀ t, NeZero (msgCard t)] (t : Fin T) (Ψ : ((Fin n → Y) → ∀ i : {i : Fin T // i ≤ t}, Fin
    (msgCard i.1)) → ((Fin n → Y) → Fin (keyCard t)) → ℝ) : ((Fintype.card ((∀ i : Fin T, (Fin n →
    Y) → Fin (msgCard i)) × (∀ i : Fin T, (Fin n → Y) → Fin (keyCard i))) : ℝ)⁻¹) * ∑ gh : (∀ i :
    Fin T, (Fin n → Y) → Fin (msgCard i)) × (∀ i : Fin T, (Fin n → Y) → Fin (keyCard i)), Ψ (fun y
    (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y) (gh.2 t) = ((Fintype.card (((Fin n → Y) → ∀ i : {i :
    Fin T // i ≤ t}, Fin (msgCard i.1)) × ((Fin n → Y) → Fin (keyCard t))) : ℝ)⁻¹) * ∑ gh' : ((Fin
    n → Y) → ∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) × ((Fin n → Y) → Fin (keyCard t)), Ψ
    gh'.1 gh'.2 := by
  let eG := (Equiv.piEquivPiSubtypeProd (fun i : Fin T ↦ i ≤ t) (fun i ↦ (Fin n → Y) → Fin (msgCard
    i))).trans (Equiv.prodCongrLeft fun _ ↦ Equiv.piComm (fun (i : {x : Fin T // x ≤ t}) (_ : Fin n
    → Y) ↦ Fin (msgCard i.1)))
  let eH := Equiv.piSplitAt t (fun i : Fin T ↦ (Fin n → Y) → Fin (keyCard i))
  let e := (Equiv.prodCongr eG eH).trans (Equiv.prodProdProdComm _ _ _ _)
  have hsum : (∑ gh : (∀ i : Fin T, (Fin n → Y) → Fin (msgCard i)) × (∀ i : Fin T, (Fin n → Y) →
      Fin (keyCard i)), Ψ (fun y (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y) (gh.2 t)) = _ :=
    e.sum_comp (fun p ↦ Function.uncurry Ψ p.1)
  rw [Fintype.card_congr e, hsum, avg_fst_eq (Function.uncurry Ψ)]; rfl
/-- **Existence of a deterministic `AASStrategy` via random binning**
(Section IV-C, lines 791–916). -/
theorem exists_good_strategyOfEncodings [MeasurableSpace Y] [MeasurableSingletonClass Y] [∀ l,
    MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)] {T n : ℕ} (p : PMF (Y × (∀ l : L,
    X l))) (aas : AdditiveAccessStructure L T) (ε : ℝ) (keyCard msgCard : Fin T → ℕ) [∀ t, NeZero
    (keyCard t)] [∀ t, NeZero (msgCard t)] : ∃ (g : ∀ t : Fin T, (Fin n → Y) → Fin (msgCard t)) (h
    : ∀ t : Fin T, (Fin n → Y) → Fin (keyCard t)),
      let strat := strategyOfEncodings p ε keyCard msgCard g h
      (∑ t : Fin T, ((∑ A ∈ aas.auth t, decodingErrorProb p strat aas t A) + (∑ U ∈ aas.unauth t,
        pmfVariationalDist ((dmsBlockPMF p n).map fun ω ↦ ((strat.msgHistoryRV aas t ω,
          strat.secretRV aas t ω), dmsBlockCoalitionRV n U ω))
          ((PMF.uniformFintype ((∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) ×
            Fin (keyCard t))).prod ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)))))) ≤
      ∑ t : Fin T, ((∑ A ∈ aas.auth t, (atypicalProb (dmsCoalitionDealerPMF p A) n ε +
        ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)))⁻¹ * Real.exp ((n : ℝ) *
          (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) +
        (∑ U ∈ aas.unauth t, (Real.sqrt ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)) *
          (keyCard t : ℝ) * Real.exp (-(n : ℝ) * (dmsCondEntropy p U -
            3 * typicalityDelta (dmsCoalitionDealerPMF p U) ε))) +
          2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε))) := by
  have ⟨⟨g, h⟩, hgh⟩ : ∃ gh : (∀ t : Fin T, (Fin n → Y) → Fin (msgCard t)) × (∀ t : Fin T, (Fin n →
      Y) → Fin (keyCard t)), (∑ t : Fin T, ((∑ A ∈ aas.auth t, seqDecodingErrorProb p n ε A (fun y
      (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y)) + (∑ U ∈ aas.unauth t, pmfVariationalDist (jointMSU
      p n U (fun y (i : {i : Fin T // i ≤ t}) ↦ gh.1 i.1 y) (gh.2 t)) ((PMF.uniformFintype
      ((∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) × Fin (keyCard t))).prod ((dmsBlockPMF p
      n).map (dmsBlockCoalitionRV n U)))))) ≤ ∑ t : Fin T, ((∑ A ∈ aas.auth t, (atypicalProb
      (dmsCoalitionDealerPMF p A) n ε + ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)))⁻¹ *
      Real.exp ((n : ℝ) * (dmsCondEntropy p A + typicalityDelta (dmsCoalitionDealerPMF p A) ε)))) +
      (∑ U ∈ aas.unauth t, (Real.sqrt ((∏ i : {i : Fin T // i ≤ t}, (msgCard i.1 : ℝ)) * (keyCard t
      : ℝ) * Real.exp (-(n : ℝ) * (dmsCondEntropy p U - 3 * typicalityDelta (dmsCoalitionDealerPMF p
      U) ε))) + 2 * atypicalProb (dmsCoalitionDealerPMF p U) n ε))) := by
    refine exists_le_of_avg_le ?_
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [Finset.sum_add_distrib, mul_add, Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (s :=
      Finset.univ) (t := aas.unauth t), Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum fun A _ ↦ ?_) (Finset.sum_le_sum fun U _ ↦ ?_)
    · rw [avg_stepEncodings_eq keyCard msgCard t (fun G _ ↦ seqDecodingErrorProb p n ε A G),
        avg_fst_eq]
      simpa [Fintype.card_pi, Fintype.card_fin] using avg_seqDecodingErrorProb_le (M := ∀ i : {i :
        Fin T // i ≤ t}, Fin (msgCard i.1)) p n ε A
    · rw [avg_stepEncodings_eq keyCard msgCard t (fun G H ↦ pmfVariationalDist (jointMSU p n U G H)
        ((PMF.uniformFintype ((∀ i : {i : Fin T // i ≤ t}, Fin (msgCard i.1)) × Fin (keyCard
        t))).prod ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))))]
      simpa [Fintype.card_pi, Fintype.card_fin] using avg_pmfVariationalDist_jointMSU_le (M := ∀ i :
        {i : Fin T // i ≤ t}, Fin (msgCard i.1)) (S := Fin (keyCard t)) p n ε U
  refine ⟨g, h, (Finset.sum_le_sum fun t _ ↦ add_le_add (Finset.sum_le_sum fun A _ ↦
    decodingErrorProb_strategyOfEncodings_le p ε keyCard msgCard g h aas t A) (le_of_eq
    (Finset.sum_congr rfl fun U _ ↦ ?_))).trans hgh⟩
  simp only [strategyOfEncodings_msgHistoryRV, strategyOfEncodings_secretRV, jointMSU_def]; rfl
end StrategyEncodings

section UniversalStrategyAssembly

/-- Equivalence between `Fin m → Fin B` and `Fin (B ^ m)` for positive `B`. -/
def piFinEquivPow (m B : ℕ) [NeZero B] : (Fin m → Fin B) ≃ Fin (B ^ m) :=
  match m with
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ i ↦ Fin.elim0 i
      left_inv := fun f ↦ funext fun i ↦ Fin.elim0 i
      right_inv := fun x ↦ by
        have hx : x.val = 0 := Nat.lt_one_iff.mp (by simpa using x.isLt)
        exact Fin.ext hx.symm }
  | m + 1 =>
    let eHead : (Fin (m + 1) → Fin B) ≃ (Fin B × (Fin m → Fin B)) :=
      { toFun := fun f ↦ (f 0, fun i ↦ f i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun f ↦ funext fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
    let ePow : Fin (B * B ^ m) ≃ Fin (B ^ (m + 1)) :=
      { toFun := Fin.cast (pow_succ' B m).symm
        invFun := Fin.cast (pow_succ' B m)
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    eHead.trans ((Equiv.prodCongr (Equiv.refl _) (piFinEquivPow m B)).trans
      (finProdFinEquiv.trans ePow))

/-- Previous cumulative message piece count $k_{t-1}$ with $k_{-1} = 0$. -/
@[expose] def kPrev {T : ℕ} (kStep : Fin T → ℕ) (t : Fin T) : ℕ :=
  if _ : t.val = 0 then 0 else kStep ⟨t.val - 1, by omega⟩

lemma kPrev_le_kStep {T : ℕ} (kStep : Fin T → ℕ) (hk_mono : Monotone kStep) (t : Fin T) :
    kPrev kStep t ≤ kStep t := by
  dsimp only [kPrev]; split_ifs with h0
  · exact Nat.zero_le _
  · exact hk_mono (Fin.mk_le_mk.mpr (Nat.sub_le t.val 1))

/-- First time step $i \le t$ whose cumulative piece count exceeds index $j$. -/
def msgStepOfIdx {T : ℕ} (kStep : Fin T → ℕ) {t : Fin T} (j : Fin (kStep t)) : Fin T :=
  (Finset.univ.filter (fun i : Fin T ↦ j.val < kStep i)).min'
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, j.isLt⟩⟩

lemma msgStepOfIdx_le {T : ℕ} (kStep : Fin T → ℕ) {t : Fin T} (j : Fin (kStep t)) :
    msgStepOfIdx kStep j ≤ t :=
  Finset.min'_le _ t (Finset.mem_filter.mpr ⟨Finset.mem_univ t, j.isLt⟩)

lemma lt_kStep_msgStepOfIdx {T : ℕ} (kStep : Fin T → ℕ) {t : Fin T} (j : Fin (kStep t)) :
    j.val < kStep (msgStepOfIdx kStep j) := by
  dsimp only [msgStepOfIdx]
  exact (Finset.mem_filter.mp (Finset.min'_mem
    (Finset.univ.filter (fun i : Fin T ↦ j.val < kStep i))
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, j.isLt⟩⟩)).2

lemma kPrev_msgStepOfIdx_le {T : ℕ} (kStep : Fin T → ℕ) {t : Fin T} (j : Fin (kStep t)) :
    kPrev kStep (msgStepOfIdx kStep j) ≤ j.val := by
  dsimp only [kPrev]; split_ifs with h0
  · exact Nat.zero_le _
  · let p : Fin T := ⟨(msgStepOfIdx kStep j).val - 1, by omega⟩
    by_contra! hlt
    have hp_mem : p ∈ Finset.univ.filter (fun i : Fin T ↦ j.val < kStep i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hlt⟩
    have hle : msgStepOfIdx kStep j ≤ p := Finset.min'_le _ p hp_mem
    have : (msgStepOfIdx kStep j).val ≤ (msgStepOfIdx kStep j).val - 1 := hle
    omega

private lemma msgStepOfIdx_unique {T : ℕ} (kStep : Fin T → ℕ) (hk_mono : Monotone kStep)
    {t : Fin T} (j : Fin (kStep t)) {i : Fin T}
    (h1 : kPrev kStep i ≤ j.val) (h2 : j.val < kStep i) :
    msgStepOfIdx kStep j = i := by
  apply le_antisymm
  · exact Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩)
  · by_contra! hlt
    have hi0 : i.val ≠ 0 := by intro hz; rw [Fin.lt_def] at hlt; omega
    have hle_pred : msgStepOfIdx kStep j ≤ ⟨i.val - 1, by omega⟩ := by
      rw [Fin.le_def]; change (msgStepOfIdx kStep j).val ≤ i.val - 1
      rw [Fin.lt_def] at hlt; omega
    have hstep_le : kStep (msgStepOfIdx kStep j) ≤ kPrev kStep i := by
      dsimp only [kPrev]; rw [dite_eq_right_iff.mpr (fun h ↦ absurd h hi0)]
      exact hk_mono hle_pred
    have hlt_j : j.val < kStep (msgStepOfIdx kStep j) := lt_kStep_msgStepOfIdx kStep j
    omega

/-- Concatenation equivalence between step-by-step incremental message history
`∀ i ≤ t, Fin (M_eps ^ (kStep i - kPrev kStep i))` and prefix binning vectors
`Fin (kStep t) → Fin M_eps` (Section IV-A, line 237 and line 252). -/
def msgHistoryConcatEquiv {T : ℕ} (kStep : Fin T → ℕ) (hk_mono : Monotone kStep)
    (M_eps : ℕ) [NeZero M_eps] (t : Fin T) :
    (∀ i : {i : Fin T // i ≤ t}, Fin (M_eps ^ (kStep i.1 - kPrev kStep i.1))) ≃
      (Fin (kStep t) → Fin M_eps) where
  toFun mHist j :=
    let i₀ := msgStepOfIdx kStep j
    (piFinEquivPow (kStep i₀ - kPrev kStep i₀) M_eps).symm
      (mHist ⟨i₀, msgStepOfIdx_le kStep j⟩)
      ⟨j.val - kPrev kStep i₀, show j.val - kPrev kStep i₀ < kStep i₀ - kPrev kStep i₀ from by
        have h1 : kPrev kStep i₀ ≤ j.val := kPrev_msgStepOfIdx_le kStep j
        have h2 : j.val < kStep i₀ := lt_kStep_msgStepOfIdx kStep j
        omega⟩
  invFun v i :=
    piFinEquivPow (kStep i.1 - kPrev kStep i.1) M_eps fun r ↦
      v ⟨kPrev kStep i.1 + r.val, by
        have hmono := hk_mono i.2
        have hle := kPrev_le_kStep kStep hk_mono i.1
        omega⟩
  left_inv mHist := by
    ext i
    dsimp only
    have hsub :
        (fun r : Fin (kStep i.1 - kPrev kStep i.1) ↦
          let j : Fin (kStep t) := ⟨kPrev kStep i.1 + r.val, by
            have hmono := hk_mono i.2
            have hle := kPrev_le_kStep kStep hk_mono i.1
            omega⟩
          let i₀ := msgStepOfIdx kStep j
          (piFinEquivPow (kStep i₀ - kPrev kStep i₀) M_eps).symm
            (mHist ⟨i₀, msgStepOfIdx_le kStep j⟩)
            ⟨j.val - kPrev kStep i₀, show j.val - kPrev kStep i₀ < kStep i₀ - kPrev kStep i₀
              from by
                have h1 : kPrev kStep i₀ ≤ j.val := kPrev_msgStepOfIdx_le kStep j
                have h2 : j.val < kStep i₀ := lt_kStep_msgStepOfIdx kStep j
                omega⟩) =
        (piFinEquivPow (kStep i.1 - kPrev kStep i.1) M_eps).symm (mHist i) := by
      funext r
      have hr1 : kPrev kStep i.1 ≤ kPrev kStep i.1 + r.val := Nat.le_add_right _ _
      have hr2 : kPrev kStep i.1 + r.val < kStep i.1 := by
        have hle := kPrev_le_kStep kStep hk_mono i.1
        omega
      have hi₀ :
          msgStepOfIdx kStep
            ⟨kPrev kStep i.1 + r.val, by
              have hmono := hk_mono i.2
              omega⟩ = i.1 :=
        msgStepOfIdx_unique kStep hk_mono _ hr1 hr2
      have hidx : kPrev kStep i.1 + r.val - kPrev kStep i.1 = r.val := by omega
      have hcast : ∀ {a b : Fin T} (hab : a = b) (ha : a ≤ t) (hb : b ≤ t)
          (r₁ : Fin (kStep a - kPrev kStep a)) (r₂ : Fin (kStep b - kPrev kStep b)),
          r₁.val = r₂.val →
          (piFinEquivPow (kStep a - kPrev kStep a) M_eps).symm (mHist ⟨a, ha⟩) r₁ =
            (piFinEquivPow (kStep b - kPrev kStep b) M_eps).symm (mHist ⟨b, hb⟩) r₂ := by
        intro a b hab ha hb r₁ r₂ hr
        subst hab
        have hrr : r₁ = r₂ := Fin.ext hr
        subst hrr
        rfl
      exact hcast hi₀ _ i.2 _ r
        (by dsimp; rw [msgStepOfIdx_unique kStep hk_mono _ hr1 hr2]; exact hidx)
    rw [hsub, Equiv.apply_symm_apply]
  right_inv v := by
    funext j
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun idx ↦ v idx)
      (Fin.ext (Nat.add_sub_of_le (kPrev_msgStepOfIdx_le kStep j)))

/-- **AAS strategy assembled from an a priori universal `BinningConfig`**
(Section IV-A, lines 230–255 of Miller–Chou, arXiv:2601.09640v1):
the binning functions `cfg = (g^b, h^b)` are fixed before knowing `aas`, while at each time step
`t` the dealer selects quantized piece counts `k (aas.auth t)` and `σ (aas.auth t) (aas.unauth t)`
and outputs the incremental message slice `(k_{t-1}, k_t]` and secret prefix `[1, σ_t]`. -/
@[expose] def universalBinningStrategy [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k)
    (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) : AASStrategy L T Y X n :=
  let kStep : Fin T → ℕ := fun t ↦ k (aas.auth t)
  let hkStep_mono : Monotone kStep := fun _ _ hst ↦ hk_mono (aas.auth_strictMono.monotone hst)
  AASStrategy.ofDirectEncoding
    (fun t ↦ S_eps ^ (σ (aas.auth t) (aas.unauth t)))
    (fun t ↦ M_eps ^ (kStep t - kPrev kStep t))
    (fun _ ↦ pow_pos (NeZero.pos S_eps) _)
    (fun _ ↦ pow_pos (NeZero.pos M_eps) _)
    (fun t y _ _ ↦ piFinEquivPow (σ (aas.auth t) (aas.unauth t)) S_eps
      (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t)) y))
    (fun t y _ _ ↦ piFinEquivPow (kStep t - kPrev kStep t) M_eps fun r ↦
      cfg.1 ⟨kPrev kStep t + r.val, show kPrev kStep t + r.val < b from by
        have hle := kPrev_le_kStep kStep hkStep_mono t
        have hkb : kStep t ≤ b := hk (aas.auth t)
        omega⟩ y)
    (fun t A xA mHist ↦
      (decodeSecret p n ε A
        (binningMsgPrefix cfg.1 (hk (aas.auth t)))
        (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t)))
        xA (msgHistoryConcatEquiv kStep hkStep_mono M_eps t mHist)).map
        (piFinEquivPow (σ (aas.auth t) (aas.unauth t)) S_eps))

@[simp, grind =] lemma universalBinningStrategy_keyCard [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k) (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) (t : Fin T) :
    (universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).keyCard t =
      S_eps ^ (σ (aas.auth t) (aas.unauth t)) := by rfl

@[simp, grind =] lemma universalBinningStrategy_msgCard [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k) (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) (t : Fin T) :
    (universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).msgCard t =
      M_eps ^ (k (aas.auth t) - kPrev (fun i ↦ k (aas.auth i)) t) := by rfl

lemma universalBinningStrategy_secretRV [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k) (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    (universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).secretRV aas t ω =
      piFinEquivPow (σ (aas.auth t) (aas.unauth t)) S_eps
        (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t)) (dmsBlockDealerRV n ω)) := by
  rw [AASStrategy.secretRV_apply]
  exact AASStrategy.dealerSecret_ofDirectEncoding _ _ _ _ _ _ _ aas _ t

lemma universalBinningStrategy_msgHistoryRV_concat [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k) (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (ω : Fin n → (Y × (∀ l : L, X l))) :
    msgHistoryConcatEquiv (fun i ↦ k (aas.auth i))
        (fun _ _ hst ↦ hk_mono (aas.auth_strictMono.monotone hst)) M_eps t
        ((universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).msgHistoryRV aas t ω) =
      binningMsgPrefix cfg.1 (hk (aas.auth t)) (dmsBlockDealerRV n ω) := by
  funext j
  dsimp only [msgHistoryConcatEquiv, Equiv.coe_fn_mk]
  rw [AASStrategy.msgHistoryRV_apply, AASStrategy.msgRV_apply]
  have hmsg : ∀ i : Fin T,
      (universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).dealerMsg
          aas (dmsBlockDealerRV n ω) i =
        piFinEquivPow (k (aas.auth i) - kPrev (fun i' ↦ k (aas.auth i')) i) M_eps fun r ↦
          cfg.1 ⟨kPrev (fun i' ↦ k (aas.auth i')) i + r.val, by
            have hle := kPrev_le_kStep (fun i' ↦ k (aas.auth i'))
              (fun _ _ hst ↦ hk_mono (aas.auth_strictMono.monotone hst)) i
            have hkb : k (aas.auth i) ≤ b := hk (aas.auth i)
            omega⟩ (dmsBlockDealerRV n ω) :=
    fun i ↦ AASStrategy.dealerMsg_ofDirectEncoding _ _ _ _ _ _ _ aas _ i
  rw [hmsg, Equiv.symm_apply_apply]
  dsimp only [binningMsgPrefix]
  exact congrArg (fun idx ↦ cfg.1 idx (dmsBlockDealerRV n ω))
    (Fin.ext (Nat.add_sub_of_le (kPrev_msgStepOfIdx_le (fun i ↦ k (aas.auth i)) j)))

/-- Reliability reduction for `universalBinningStrategy` to the prefix `seqDecodingErrorProb`. -/
theorem decodingErrorProb_universalBinningStrategy_le [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    [∀ l, MeasurableSpace (X l)] [∀ l, MeasurableSingletonClass (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k) (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (A : Finset L) :
    decodingErrorProb p
        (universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas) aas t A ≤
      seqDecodingErrorProb p n ε A (binningMsgPrefix cfg.1 (hk (aas.auth t))) := by
  rw [decodingErrorProb_def]
  have hsub :
      {ω | (universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).decodedSecretRV
          aas t A ω ≠
        some ((universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).secretRV
          aas t ω)} ⊆
      {ω | decodeSecret p n ε A
          (binningMsgPrefix cfg.1 (hk (aas.auth t)))
          (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t)))
          (dmsBlockCoalitionRV n A ω)
          (binningMsgPrefix cfg.1 (hk (aas.auth t)) (dmsBlockDealerRV n ω)) ≠
        some (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t))
          (dmsBlockDealerRV n ω))} := by
    intro ω hne hdec
    apply hne
    rw [AASStrategy.decodedSecretRV_apply]
    change ((decodeSecret p n ε A
      (binningMsgPrefix cfg.1 (hk (aas.auth t)))
      (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t)))
      (dmsBlockCoalitionRV n A ω)
      (msgHistoryConcatEquiv (fun i ↦ k (aas.auth i))
        (fun _ _ hst ↦ hk_mono (aas.auth_strictMono.monotone hst)) M_eps t
        ((universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).msgHistoryRV
          aas t ω))).map
      (piFinEquivPow (σ (aas.auth t) (aas.unauth t)) S_eps)) =
      some ((universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas).secretRV aas t ω)
    rw [universalBinningStrategy_msgHistoryRV_concat, universalBinningStrategy_secretRV, hdec]
    rfl
  exact (measureReal_mono hsub).trans (secretDecodingErrorProb_le_seqDecodingErrorProb p n ε A _ _)

private instance instNeZero_keyCard_tb {T n : ℕ} (strat : AASStrategy L T Y X n)
    (t : Fin T) : NeZero (strat.keyCard t) :=
  ⟨(strat.keyCard_pos t).ne'⟩

private instance instNeZero_msgCard_tb {T n : ℕ} (strat : AASStrategy L T Y X n)
    (t : Fin T) : NeZero (strat.msgCard t) :=
  ⟨(strat.msgCard_pos t).ne'⟩

/-- Secrecy variational-distance identity equating `universalBinningStrategy` to `jointMSU`. -/
theorem pmfVariationalDist_universalBinningStrategy_eq [DecidableEq L] [Fintype Y] [DecidableEq Y]
    [∀ l, Fintype (X l)] [∀ l, DecidableEq (X l)]
    {T n b M_eps S_eps : ℕ} [NeZero M_eps] [NeZero S_eps]
    (p : PMF (Y × (∀ l : L, X l))) (ε : ℝ)
    (k : Finset (Finset L) → ℕ) (σ : Finset (Finset L) → Finset (Finset L) → ℕ)
    (hk : ∀ A_t, k A_t ≤ b) (hσ : ∀ A_t U_t, σ A_t U_t ≤ b)
    (hk_mono : Monotone k) (cfg : BinningConfig Y n b M_eps S_eps)
    (aas : AdditiveAccessStructure L T) (t : Fin T) (U : Finset L) :
    let strat := universalBinningStrategy (X := X) p ε k σ hk hσ hk_mono cfg aas
    pmfVariationalDist ((dmsBlockPMF p n).map fun ω ↦
        ((strat.msgHistoryRV aas t ω, strat.secretRV aas t ω), dmsBlockCoalitionRV n U ω))
      ((@PMF.uniformFintype
          ((∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) × Fin (strat.keyCard t))
          inferInstance
          ⟨(fun i ↦ ⟨0, strat.msgCard_pos i.1⟩, ⟨0, strat.keyCard_pos t⟩)⟩).prod
        ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) =
    pmfVariationalDist
      (jointMSU p n U (binningMsgPrefix cfg.1 (hk (aas.auth t)))
        (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t))))
      ((PMF.uniformFintype
          ((Fin (k (aas.auth t)) → Fin M_eps) ×
            (Fin (σ (aas.auth t) (aas.unauth t)) → Fin S_eps))).prod
        ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))) := by
  intro strat
  let eM : (∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) ≃
      (Fin (k (aas.auth t)) → Fin M_eps) :=
    msgHistoryConcatEquiv (fun i ↦ k (aas.auth i))
      (fun _ _ hst ↦ hk_mono (aas.auth_strictMono.monotone hst)) M_eps t
  let eS : Fin (strat.keyCard t) ≃ (Fin (σ (aas.auth t) (aas.unauth t)) → Fin S_eps) :=
    (piFinEquivPow (σ (aas.auth t) (aas.unauth t)) S_eps).symm
  let eMS := Equiv.prodCongr eM eS
  let e := Equiv.prodCongr eMS (Equiv.refl (Fin n → ∀ l : U, X l.1))
  rw [← pmfVariationalDist_map_equiv e]
  have h1 :
      ((dmsBlockPMF p n).map fun ω ↦
          ((strat.msgHistoryRV aas t ω, strat.secretRV aas t ω),
            dmsBlockCoalitionRV n U ω)).map e =
        jointMSU p n U (binningMsgPrefix cfg.1 (hk (aas.auth t)))
          (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t))) := by
    rw [PMF.map_comp]
    refine congrArg ((dmsBlockPMF p n).map) (funext fun ω ↦ ?_)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact universalBinningStrategy_msgHistoryRV_concat p ε k σ hk hσ hk_mono cfg aas t ω
    · dsimp only [e, eMS, Equiv.prodCongr_apply, Prod.map_apply]
      change eS (strat.secretRV aas t ω) = _
      rw [show strat.secretRV aas t ω =
        piFinEquivPow (σ (aas.auth t) (aas.unauth t)) S_eps
          (binningSecretPrefix cfg.2 (hσ (aas.auth t) (aas.unauth t)) (dmsBlockDealerRV n ω))
        from universalBinningStrategy_secretRV p ε k σ hk hσ hk_mono cfg aas t ω]
      exact Equiv.symm_apply_apply _ _
  have h2 :
      ((@PMF.uniformFintype
            ((∀ i : {i : Fin T // i ≤ t}, Fin (strat.msgCard i.1)) × Fin (strat.keyCard t))
            inferInstance
            ⟨(fun i ↦ ⟨0, strat.msgCard_pos i.1⟩, ⟨0, strat.keyCard_pos t⟩)⟩).prod
          ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U))).map e =
        (PMF.uniformFintype
            ((Fin (k (aas.auth t)) → Fin M_eps) ×
              (Fin (σ (aas.auth t) (aas.unauth t)) → Fin S_eps))).prod
          ((dmsBlockPMF p n).map (dmsBlockCoalitionRV n U)) := by
    ext ⟨ms, xU⟩
    rw [pmf_map_equiv_apply e]
    dsimp only [e, eMS, Equiv.prodCongr_symm, Equiv.refl_symm, Equiv.prodCongr_apply,
      Prod.map_apply, Equiv.refl_apply]
    rw [PMF.prod_apply, PMF.prod_apply, PMF.uniformFintype_apply,
      PMF.uniformFintype_apply, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_congr eM, Fintype.card_congr eS]; rfl
  rw [h1, h2]

end UniversalStrategyAssembly
end BinningEnsembleAndExistence
end Papers.arxiv_2601_09640
end
