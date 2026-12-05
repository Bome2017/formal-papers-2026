module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charalambos D. Charalambous, Stelios Louka,
   Photios A. Stavrou, "Information-Theoretic Meta Dynamic Programming for Signalling and
   Control of POMDPs", arXiv:2606.17743 (v1), https://arxiv.org/abs/2606.17743. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.Entropy.Conditional
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite
/-!
# POMDP Signalling, Control-Coding Capacity, and Information-Theoretic Foundations
This module formalizes the foundational definitions and properties of Section II of
arXiv:2606.17743v1 under standard Lean axioms:
- **Section II-A**: discrete Shannon entropy `rvEntropy`, conditional entropy `rvCondEntropy`,
  mutual information `rvMutualInfo`, conditional mutual information `rvCondMutualInfo`, Markov chain
  `IsCondIndep`, explicit log-ratio formula (`rvCondMutualInfo_eq_sum_log`), chain rules, data
  processing, and Fano's inequality (`rvCondEntropy_le_binEntropy_add_mul_log`).
- **Section II-B**: finite-horizon POMDPs (`POMDP`), prefix histories (`histBefore`, `histThrough`,
  `takePrefix`), randomized strategies (`RandStrategy`, `trajWithNextPMF`, `trajPMF`,
  `admissibleStrategies`), operational codes (`DetStrategy`, `EncoderStrategy`, `OperationalCode`,
  `codeJointPMF`, `admissibleEncoders`), channel and controller Markov chains, induced strategy
  `codeInducedStrategy`, error probability `codeErrorProb`, and capacity `operationalCCCapacity`.
- **Section II-C**: message-observation mutual information `codeMutualInfo`, directed information
  `directedInfoStep` and `directedInfo`, and capacities `infoCCCapacityFinite` and `infoCCCapacity`.
-/
@[expose] public section
noncomputable section
open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set
namespace Papers.arxiv_2606_17743
/-! ## Prefix History Truncations -/
section PrefixHistories
variable {α : Type*} {n : ℕ}
/-- Prefix history $w^{t-1} = (w_0, \ldots, w_{t-1})$ strictly before $t \in \mathrm{Fin}\,n$. -/
def histBefore (t : Fin n) (w : Fin n → α) : Fin t.1 → α := fun i ↦ w ⟨i.1, i.2.trans t.2⟩
/-- Definitional unfolding of `histBefore`. -/
lemma histBefore_def (t : Fin n) (w : Fin n → α) :
    histBefore t w = fun i ↦ w ⟨i.1, i.2.trans t.2⟩ := rfl
/-- Pointwise evaluation of `histBefore`. -/
@[simp, grind =] lemma histBefore_apply (t : Fin n) (w : Fin n → α) (i : Fin t.1) :
    histBefore t w i = w ⟨i.1, i.2.trans t.2⟩ := rfl
/-- Prefix history $w^t = (w_0, \ldots, w_t)$ up to and including $t \in \mathrm{Fin}\,n$. -/
def histThrough (t : Fin n) (w : Fin n → α) : Fin (t.1 + 1) → α :=
  fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 t.2⟩
/-- Definitional unfolding of `histThrough`. -/
lemma histThrough_def (t : Fin n) (w : Fin n → α) :
    histThrough t w = fun i ↦ w ⟨i.1, Nat.lt_of_lt_of_le i.2 t.2⟩ := rfl
/-- Pointwise evaluation of `histThrough`. -/
@[simp, grind =] lemma histThrough_apply (t : Fin n) (w : Fin n → α) (i : Fin (t.1 + 1)) :
    histThrough t w i = w ⟨i.1, Nat.lt_of_lt_of_le i.2 t.2⟩ := rfl
/-- Prefix of length $k \le n$ of a length-$n$ trajectory $w : \mathrm{Fin}\,n \to \alpha$. -/
def takePrefix (k : ℕ) (hk : k ≤ n) (w : Fin n → α) : Fin k → α := fun i ↦ w ⟨i.1, i.2.trans_le hk⟩
/-- Definitional unfolding of `takePrefix`. -/
lemma takePrefix_def (k : ℕ) (hk : k ≤ n) (w : Fin n → α) :
    takePrefix k hk w = fun i ↦ w ⟨i.1, i.2.trans_le hk⟩ := rfl
/-- Pointwise evaluation of `takePrefix`. -/
@[simp, grind =] lemma takePrefix_apply (k : ℕ) (hk : k ≤ n) (w : Fin n → α) (i : Fin k) :
    takePrefix k hk w i = w ⟨i.1, i.2.trans_le hk⟩ := rfl
/-- Taking the full prefix of length $n$ returns $w$. -/
@[simp] lemma takePrefix_self (w : Fin n → α) : takePrefix n le_rfl w = w := rfl
/-- Iterated prefix truncation composes to a single prefix truncation. -/
@[simp] lemma takePrefix_takePrefix {k m : ℕ} (hkm : k ≤ m) (hmn : m ≤ n) (w : Fin n → α) :
    takePrefix k hkm (takePrefix m hmn w) = takePrefix k (hkm.trans hmn) w := rfl
/-- `histBefore t w` coincides with `takePrefix t.1 t.2.le w`. -/
lemma histBefore_eq_takePrefix (t : Fin n) (w : Fin n → α) :
    histBefore t w = takePrefix t.1 t.2.le w := rfl
/-- `histThrough t w` coincides with `takePrefix (t.1 + 1) t.2 w`. -/
lemma histThrough_eq_takePrefix (t : Fin n) (w : Fin n → α) :
    histThrough t w = takePrefix (t.1 + 1) t.2 w := rfl
/-- At `Fin.last n`, `histBefore` is `Fin.init`. -/
@[simp] lemma histBefore_last (w : Fin (n + 1) → α) :
    histBefore (Fin.last n) w = Fin.init w := by ext i; rfl
/-- At `t.castSucc`, `histBefore` restricts to `Fin.init w`. -/
@[simp] lemma histBefore_castSucc (t : Fin n) (w : Fin (n + 1) → α) :
    histBefore t.castSucc w = histBefore t (Fin.init w) := by ext i; rfl
/-- At `Fin.last n`, `histThrough` is the identity on `Fin (n + 1) → α`. -/
@[simp] lemma histThrough_last (w : Fin (n + 1) → α) :
    histThrough (Fin.last n) w = w := by ext i; rfl
/-- At `t.castSucc`, `histThrough` restricts to `Fin.init w`. -/
@[simp] lemma histThrough_castSucc (t : Fin n) (w : Fin (n + 1) → α) :
    histThrough t.castSucc w = histThrough t (Fin.init w) := by ext i; rfl
/-- `histBefore` of a `takePrefix` is `histBefore` at the cast index. -/
@[simp] lemma histBefore_takePrefix {k : ℕ} (hk : k ≤ n) (s : Fin k) (w : Fin n → α) :
    histBefore s (takePrefix k hk w) = histBefore ⟨s.1, s.2.trans_le hk⟩ w := rfl
/-- `histThrough` of a `takePrefix` is `histThrough` at the cast index. -/
@[simp] lemma histThrough_takePrefix {k : ℕ} (hk : k ≤ n) (s : Fin k) (w : Fin n → α) :
    histThrough s (takePrefix k hk w) = histThrough ⟨s.1, s.2.trans_le hk⟩ w := rfl
/-- `takePrefix` of length $n$ on `Fin.snoc w a` recovers $w$. -/
@[simp] lemma takePrefix_snoc_self (w : Fin n → α) (a : α) :
    takePrefix n (Nat.le_succ n) (Fin.snoc w a) = w := by ext i; simp [takePrefix, Fin.snoc, i.2]
/-- `histBefore` on `Fin.snoc w a` at any index $s \in \mathrm{Fin}(n + 1)$ depends only on $w$. -/
lemma histBefore_snoc (s : Fin (n + 1)) (w : Fin n → α) (a : α) :
    histBefore s (Fin.snoc w a) = takePrefix s.1 (Nat.lt_succ_iff.mp s.2) w := by
  ext i
  have hi : i.1 < n := Nat.lt_of_lt_of_le i.2 (Nat.lt_succ_iff.mp s.2)
  simp [histBefore, takePrefix, Fin.snoc, hi]
/-- `histThrough t w` decomposes as `Fin.snoc (histBefore t w) (w t)`. -/
lemma histThrough_eq_snoc (t : Fin n) (w : Fin n → α) :
    histThrough t w = Fin.snoc (histBefore t w) (w t) := by
  ext i
  refine Fin.lastCases (by simp [histThrough]) (fun j ↦ ?_) i
  simp [histThrough, histBefore, Fin.snoc_castSucc]
/-- `Fin.init` of `histThrough t w` is `histBefore t w`. -/
@[simp] lemma init_histThrough (t : Fin n) (w : Fin n → α) :
    Fin.init (histThrough t w) = histBefore t w := by rw [histThrough_eq_snoc, Fin.init_snoc]
/-- Evaluating `histThrough t w` at `Fin.last t.1` yields `w t`. -/
@[simp] lemma histThrough_apply_last (t : Fin n) (w : Fin n → α) :
    histThrough t w (Fin.last t.1) = w t := rfl
end PrefixHistories
/-! ## Section II-A: Random-Variable Entropy, Conditional Mutual Information, and Markov Chains -/
section InformationFoundations
variable {Ω α β γ δ : Type*}
/-- Discrete Shannon entropy $H^\mu(U) = H_{\mathbb{R}}(U_\# \mu)$ of $U : \Omega \to \alpha$. -/
def rvEntropy [Fintype α] (μ : PMF Ω) (U : Ω → α) : ℝ :=
  InformationTheory.pmfShannonEntropyReal (μ.map U)
/-- Definitional unfolding of `rvEntropy`. -/
lemma rvEntropy_def [Fintype α] (μ : PMF Ω) (U : Ω → α) :
    rvEntropy μ U = InformationTheory.pmfShannonEntropyReal (μ.map U) := rfl
private lemma rvEntropy_eq_shannonEntropyRVReal [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ : PMF Ω) (U : Ω → α) :
    rvEntropy μ U = InformationTheory.shannonEntropyRVReal U μ.toMeasure := by
  rw [rvEntropy, InformationTheory.shannonEntropyRVReal_def,
    ← InformationTheory.shannonEntropyReal_toMeasure, PMF.toMeasure_map U μ Measurable.of_discrete]
/-- Random-variable Shannon entropy is nonnegative. -/
theorem rvEntropy_nonneg [Fintype α] (μ : PMF Ω) (U : Ω → α) : 0 ≤ rvEntropy μ U :=
  InformationTheory.pmfShannonEntropyReal_nonneg (μ.map U)
/-- Random-variable Shannon entropy is at most $\log |\alpha|$. -/
theorem rvEntropy_le_log_card [Fintype α] (μ : PMF Ω) (U : Ω → α) :
    rvEntropy μ U ≤ Real.log (Fintype.card α) :=
  InformationTheory.pmfShannonEntropyReal_le_log_card (μ.map U)
/-- Random-variable Shannon entropy equals $\log |\alpha|$ iff $U_\# \mu$ is uniform on $\alpha$. -/
theorem rvEntropy_eq_log_card_iff [Fintype α] [Nonempty α] (μ : PMF Ω) (U : Ω → α) :
    rvEntropy μ U = Real.log (Fintype.card α) ↔ μ.map U = PMF.uniformFintype α :=
  InformationTheory.pmfShannonEntropyReal_eq_log_card_iff (μ.map U)
/-- If $U_\# \mu = \mathrm{PMF.uniformFintype}\,\alpha$, then $H^\mu(U) = \log |\alpha|$. -/
theorem rvEntropy_of_map_eq_uniformFintype [Fintype α] [Nonempty α] {μ : PMF Ω} {U : Ω → α}
    (h : μ.map U = PMF.uniformFintype α) : rvEntropy μ U = Real.log (Fintype.card α) :=
  (rvEntropy_eq_log_card_iff μ U).2 h
/-- The Shannon entropy of the identity under `PMF.uniformFintype α` is $\log |\alpha|$. -/
@[simp] theorem rvEntropy_uniformFintype [Fintype α] [Nonempty α] :
    rvEntropy (PMF.uniformFintype α) id = Real.log (Fintype.card α) :=
  rvEntropy_of_map_eq_uniformFintype (PMF.map_id _)
/-- Random-variable Shannon entropy of a constant vanishes. -/
@[simp] theorem rvEntropy_const [Fintype α] (μ : PMF Ω) (c : α) : rvEntropy μ (fun _ ↦ c) = 0 := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  rw [rvEntropy_eq_shannonEntropyRVReal, InformationTheory.shannonEntropyRVReal_const]
/-- Random-variable Shannon entropy is invariant under post-composition by an equivalence. -/
theorem rvEntropy_comp_equiv [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (e : α ≃ β) :
    rvEntropy μ (e ∘ U) = rvEntropy μ U := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let eM : α ≃ᵐ β := ⟨e, Measurable.of_discrete, Measurable.of_discrete⟩
  rw [rvEntropy_eq_shannonEntropyRVReal, rvEntropy_eq_shannonEntropyRVReal]
  exact InformationTheory.shannonEntropyRVReal_comp_equiv eM Measurable.of_discrete.aemeasurable
/-- Conditional Shannon entropy $H^\mu(U \mid V) = H^\mu(U, V) - H^\mu(V)$ of $U$ given $V$. -/
def rvCondEntropy [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) : ℝ :=
  rvEntropy μ (fun ω ↦ (U ω, V ω)) - rvEntropy μ V
/-- Definitional unfolding of `rvCondEntropy`. -/
lemma rvCondEntropy_def [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvCondEntropy μ U V = rvEntropy μ (fun ω ↦ (U ω, V ω)) - rvEntropy μ V := rfl
private lemma rvCondEntropy_eq_condEntropyRVReal [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α] [Fintype β] [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvCondEntropy μ U V = InformationTheory.condEntropyRVReal U V μ.toMeasure := by
  rw [rvCondEntropy, rvEntropy_eq_shannonEntropyRVReal, rvEntropy_eq_shannonEntropyRVReal,
    InformationTheory.shannonEntropyRVReal_prod_eq_right Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, add_sub_cancel_left]
/-- Binary chain rule $H^\mu(U, V) = H^\mu(V) + H^\mu(U \mid V)$. -/
theorem rvEntropy_prod_eq_right [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvEntropy μ (fun ω ↦ (U ω, V ω)) = rvEntropy μ V + rvCondEntropy μ U V := by
  rw [rvCondEntropy]; ring
/-- Binary chain rule $H^\mu(U, V) = H^\mu(U) + H^\mu(V \mid U)$. -/
theorem rvEntropy_prod_eq_left [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvEntropy μ (fun ω ↦ (U ω, V ω)) = rvEntropy μ U + rvCondEntropy μ V U := by
  have hswap : rvEntropy μ (fun ω ↦ (U ω, V ω)) = rvEntropy μ (fun ω ↦ (V ω, U ω)) := by
    change rvEntropy μ (Equiv.prodComm β α ∘ fun ω ↦ (V ω, U ω)) = _
    exact rvEntropy_comp_equiv μ (fun ω ↦ (V ω, U ω)) (Equiv.prodComm β α)
  rw [hswap, rvEntropy_prod_eq_right]
/-- Conditional Shannon entropy is nonnegative. -/
theorem rvCondEntropy_nonneg [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    0 ≤ rvCondEntropy μ U V := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy_eq_condEntropyRVReal]
  exact InformationTheory.condEntropyRVReal_nonneg U V μ.toMeasure
/-- Conditioning reduces Shannon entropy: $H^\mu(U \mid V) \le H^\mu(U)$. -/
theorem rvCondEntropy_le_rvEntropy [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvCondEntropy μ U V ≤ rvEntropy μ U := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy_eq_condEntropyRVReal, rvEntropy_eq_shannonEntropyRVReal]
  exact InformationTheory.condEntropyRVReal_le_shannonEntropyRVReal
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
/-- A deterministic function of the conditioning variable has zero conditional entropy. -/
@[simp] theorem rvCondEntropy_comp_self [Fintype α] [Fintype β]
    (μ : PMF Ω) (g : β → α) (V : Ω → β) : rvCondEntropy μ (g ∘ V) V = 0 := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy_eq_condEntropyRVReal]
  exact InformationTheory.condEntropyRVReal_comp_self Measurable.of_discrete
    Measurable.of_discrete.aemeasurable
/-- Conditional entropy of a constant random variable vanishes. -/
@[simp] theorem rvCondEntropy_const_left [Fintype α] [Fintype β]
    (μ : PMF Ω) (c : α) (V : Ω → β) : rvCondEntropy μ (fun _ ↦ c) V = 0 :=
  rvCondEntropy_comp_self μ (fun _ ↦ c) V
/-- Conditioning on a constant leaves Shannon entropy unchanged. -/
@[simp] theorem rvCondEntropy_const_right [Fintype α] [Fintype β]
    (μ : PMF Ω) (U : Ω → α) (c : β) : rvCondEntropy μ U (fun _ ↦ c) = rvEntropy μ U := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy_eq_condEntropyRVReal, rvEntropy_eq_shannonEntropyRVReal]
  exact InformationTheory.condEntropyRVReal_const_right c Measurable.of_discrete.aemeasurable
/-- Conditional entropy is invariant under equivalences on the first argument. -/
theorem rvCondEntropy_comp_equiv_left [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (e : α ≃ γ) :
    rvCondEntropy μ (e ∘ U) V = rvCondEntropy μ U V := by
  rw [rvCondEntropy, rvCondEntropy,
    ← rvEntropy_comp_equiv μ (fun ω ↦ (U ω, V ω)) (e.prodCongr (Equiv.refl β))]; rfl
/-- Conditional entropy is invariant under equivalences on the conditioning argument. -/
theorem rvCondEntropy_comp_equiv_right [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (e : β ≃ γ) :
    rvCondEntropy μ U (e ∘ V) = rvCondEntropy μ U V := by
  rw [rvCondEntropy, rvCondEntropy, rvEntropy_comp_equiv μ V e,
    ← rvEntropy_comp_equiv μ (fun ω ↦ (U ω, V ω)) ((Equiv.refl α).prodCongr e)]; rfl
/-- Conditional chain rule: $H^\mu(U, V \mid W) = H^\mu(V \mid W) + H^\mu(U \mid V, W)$. -/
theorem rvCondEntropy_prod_left [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) : rvCondEntropy μ (fun ω ↦ (U ω, V ω)) W =
      rvCondEntropy μ V W + rvCondEntropy μ U (fun ω ↦ (V ω, W ω)) := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤; have _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy_eq_condEntropyRVReal, rvCondEntropy_eq_condEntropyRVReal,
    rvCondEntropy_eq_condEntropyRVReal]
  exact InformationTheory.condEntropyRVReal_prod_left Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
/-- Post-processing the conditioning variable cannot decrease conditional entropy. -/
theorem rvCondEntropy_le_comp_right [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (h : β → γ) :
    rvCondEntropy μ U V ≤ rvCondEntropy μ U (h ∘ V) := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤; have _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  rw [rvCondEntropy_eq_condEntropyRVReal, rvCondEntropy_eq_condEntropyRVReal]
  exact InformationTheory.condEntropyRVReal_le_comp_right Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete
/-- Adding a deterministic function $f(U, W)$ to the first argument preserves `rvCondEntropy`. -/
theorem rvCondEntropy_fun_left_eq [Fintype α] [Fintype γ] [Fintype δ]
    (μ : PMF Ω) (U : Ω → α) (W : Ω → γ) (f : α × γ → δ) :
    rvCondEntropy μ (fun ω ↦ (U ω, f (U ω, W ω))) W = rvCondEntropy μ U W := by
  have hswap : rvCondEntropy μ (fun ω ↦ (U ω, f (U ω, W ω))) W =
      rvCondEntropy μ (fun ω ↦ (f (U ω, W ω), U ω)) W := by
    change rvCondEntropy μ (Equiv.prodComm δ α ∘ fun ω ↦ (f (U ω, W ω), U ω)) W = _
    exact rvCondEntropy_comp_equiv_left μ _ W (Equiv.prodComm δ α)
  have hdet : rvCondEntropy μ (fun ω ↦ f (U ω, W ω)) (fun ω ↦ (U ω, W ω)) = 0 :=
    rvCondEntropy_comp_self μ f (fun ω ↦ (U ω, W ω))
  rw [hswap, rvCondEntropy_prod_left, hdet, add_zero]
/-- Adding a deterministic function $f(W)$ to the conditioning part preserves `rvCondEntropy`. -/
theorem rvCondEntropy_fun_right_eq [Fintype α] [Fintype γ] [Fintype δ]
    (μ : PMF Ω) (U : Ω → α) (W : Ω → γ) (f : γ → δ) :
    rvCondEntropy μ U (fun ω ↦ (f (W ω), W ω)) = rvCondEntropy μ U W := by
  have h1 := rvCondEntropy_prod_left μ U (fun ω ↦ f (W ω)) W
  have h2 : rvCondEntropy μ (fun ω ↦ (U ω, f (W ω))) W =
      rvCondEntropy μ (fun ω ↦ (f (W ω), U ω)) W := by
    change rvCondEntropy μ (Equiv.prodComm δ α ∘ fun ω ↦ (f (W ω), U ω)) W = _
    exact rvCondEntropy_comp_equiv_left μ _ W (Equiv.prodComm δ α)
  have h3 := rvCondEntropy_prod_left μ (fun ω ↦ f (W ω)) U W
  have hdet1 : rvCondEntropy μ (fun ω ↦ f (W ω)) W = 0 := rvCondEntropy_comp_self μ f W
  have hdet2 : rvCondEntropy μ (fun ω ↦ f (W ω)) (fun ω ↦ (U ω, W ω)) = 0 :=
    rvCondEntropy_comp_self μ (fun p : α × γ ↦ f p.2) (fun ω ↦ (U ω, W ω))
  linarith
private lemma toMeasure_real_ne_eq_sum [Fintype Ω] [DecidableEq α] [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (d : β → α) :
    μ.toMeasure.real {ω | d (V ω) ≠ U ω} = ∑ ω : Ω, if d (V ω) ≠ U ω then (μ ω).toReal else 0 := by
  rw [Measure.real, μ.toMeasure_apply MeasurableSet.of_discrete, tsum_fintype,
    ENNReal.toReal_sum fun ω _ ↦ by
      by_cases h : ω ∈ {ω | d (V ω) ≠ U ω} <;> simp [h, μ.apply_ne_top]]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases h : d (V ω) ≠ U ω <;> simp [h]
/-- **Sharp Fano inequality** for `rvCondEntropy` when $2 \le |\alpha|$. -/
theorem rvCondEntropy_le_binEntropy_add_mul_log_sub_one [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] (hcard : 2 ≤ Fintype.card α) (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (d : β → α) :
    let ε := ∑ ω : Ω, if d (V ω) ≠ U ω then (μ ω).toReal else 0
    rvCondEntropy μ U V ≤ Real.binEntropy ε + ε * Real.log ((Fintype.card α : ℝ) - 1) := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  intro ε; rw [rvCondEntropy_eq_condEntropyRVReal,
    show ε = μ.toMeasure.real {ω | d (V ω) ≠ U ω} from (toMeasure_real_ne_eq_sum μ U V d).symm]
  exact InformationTheory.condEntropyRVReal_le_binEntropy_add_mul_log hcard
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable Measurable.of_discrete
/-- **Fano's inequality** bounding conditional entropy via decoding error probability. -/
theorem rvCondEntropy_le_binEntropy_add_mul_log [Fintype Ω] [Fintype α] [DecidableEq α]
    [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (d : β → α) :
    let ε := ∑ ω : Ω, if d (V ω) ≠ U ω then (μ ω).toReal else 0
    rvCondEntropy μ U V ≤ Real.binEntropy ε + ε * Real.log (Fintype.card α) := by
  intro ε
  by_cases hcard : 2 ≤ Fintype.card α
  · have hε_nn : 0 ≤ ε := Finset.sum_nonneg fun ω _ ↦ by
      split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
    have hc : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast hcard
    have hlog : Real.log ((Fintype.card α : ℝ) - 1) ≤ Real.log (Fintype.card α) :=
      Real.log_le_log (by linarith) (by linarith)
    exact (rvCondEntropy_le_binEntropy_add_mul_log_sub_one hcard μ U V d).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hlog hε_nn) _)
  · have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    obtain ⟨ω₀, _⟩ := μ.support_nonempty
    have hU : U = fun _ ↦ U ω₀ := funext fun ω ↦ Subsingleton.elim _ _
    have hε0 : ε = 0 := Finset.sum_eq_zero fun ω _ ↦
      ite_eq_right (not_not.2 (Subsingleton.elim _ _))
    rw [hU, rvCondEntropy_const_left, hε0, Real.binEntropy_zero, zero_mul, add_zero]
/-- Mutual information $I^\mu(U; V) = H^\mu(U) - H^\mu(U \mid V)$. -/
def rvMutualInfo [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) : ℝ :=
  rvEntropy μ U - rvCondEntropy μ U V
/-- Definitional unfolding of `rvMutualInfo`. -/
lemma rvMutualInfo_def [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvMutualInfo μ U V = rvEntropy μ U - rvCondEntropy μ U V := rfl
/-- Decomposition $H^\mu(U) = H^\mu(U \mid V) + I^\mu(U; V)$. -/
theorem rvEntropy_eq_rvCondEntropy_add_rvMutualInfo [Fintype α] [Fintype β]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvEntropy μ U = rvCondEntropy μ U V + rvMutualInfo μ U V := by rw [rvMutualInfo]; ring
/-- Mutual information in terms of marginal and joint entropies. -/
theorem rvMutualInfo_eq_add_sub_joint [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvMutualInfo μ U V = rvEntropy μ U + rvEntropy μ V - rvEntropy μ (fun ω ↦ (U ω, V ω)) := by
  rw [rvMutualInfo, rvCondEntropy]; ring
/-- Mutual information is symmetric: $I^\mu(U; V) = I^\mu(V; U)$. -/
theorem rvMutualInfo_comm [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    rvMutualInfo μ U V = rvMutualInfo μ V U := by
  have hswap : rvEntropy μ (fun ω ↦ (U ω, V ω)) = rvEntropy μ (fun ω ↦ (V ω, U ω)) := by
    change rvEntropy μ (Equiv.prodComm β α ∘ fun ω ↦ (V ω, U ω)) = _
    exact rvEntropy_comp_equiv μ (fun ω ↦ (V ω, U ω)) (Equiv.prodComm β α)
  rw [rvMutualInfo_eq_add_sub_joint, rvMutualInfo_eq_add_sub_joint, hswap]; ring
/-- Mutual information is nonnegative: $0 \le I^\mu(U; V)$. -/
theorem rvMutualInfo_nonneg [Fintype α] [Fintype β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) :
    0 ≤ rvMutualInfo μ U V := sub_nonneg.2 (rvCondEntropy_le_rvEntropy μ U V)
/-- Conditional mutual information $I^\mu(U; V \mid W) = H^\mu(U \mid W) - H^\mu(U \mid V, W)$. -/
def rvCondMutualInfo [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) : ℝ :=
  rvCondEntropy μ U W - rvCondEntropy μ U (fun ω ↦ (V ω, W ω))
/-- Definitional unfolding of `rvCondMutualInfo`. -/
lemma rvCondMutualInfo_def [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    rvCondMutualInfo μ U V W = rvCondEntropy μ U W - rvCondEntropy μ U (fun ω ↦ (V ω, W ω)) := rfl
private lemma rvCondMutualInfo_eq_condMutualInfoRVReal [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype α] [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [Fintype β] [MeasurableSpace β] [DiscreteMeasurableSpace β] [Fintype γ] [MeasurableSpace γ]
    [DiscreteMeasurableSpace γ] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    rvCondMutualInfo μ U V W = InformationTheory.condMutualInfoRVReal U V W μ.toMeasure := by
  rw [rvCondMutualInfo, rvCondEntropy_eq_condEntropyRVReal, rvCondEntropy_eq_condEntropyRVReal,
    InformationTheory.condMutualInfoRVReal_eq_cond_sub Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
/-- Three-conditional-entropy identity. -/
theorem rvCondMutualInfo_eq_condEntropy_add_sub [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) : rvCondMutualInfo μ U V W =
      rvCondEntropy μ U W + rvCondEntropy μ V W - rvCondEntropy μ (fun ω ↦ (U ω, V ω)) W := by
  rw [rvCondMutualInfo, rvCondEntropy_prod_left]; ring
/-- Conditional mutual information is symmetric: $I^\mu(U; V \mid W) = I^\mu(V; U \mid W)$. -/
theorem rvCondMutualInfo_comm [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    rvCondMutualInfo μ U V W = rvCondMutualInfo μ V U W := by
  rw [rvCondMutualInfo_eq_condEntropy_add_sub, rvCondMutualInfo_eq_condEntropy_add_sub,
    ← rvCondEntropy_comp_equiv_left μ (fun ω ↦ (V ω, U ω)) W (Equiv.prodComm β α)]
  dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap_prod_mk]; ring
/-- Conditional mutual information is nonnegative: $0 \le I^\mu(U; V \mid W)$. -/
theorem rvCondMutualInfo_nonneg [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) : 0 ≤ rvCondMutualInfo μ U V W := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤; have _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  rw [rvCondMutualInfo_eq_condMutualInfoRVReal]
  exact InformationTheory.condMutualInfoRVReal_nonneg Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
/-- Conditioning on a constant reduces conditional mutual information to mutual information. -/
@[simp] theorem rvCondMutualInfo_const_right [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (c : γ) :
    rvCondMutualInfo μ U V (fun _ ↦ c) = rvMutualInfo μ U V := by
  rw [rvCondMutualInfo_eq_condEntropy_add_sub, rvCondEntropy_const_right,
    rvCondEntropy_const_right, rvCondEntropy_const_right, rvMutualInfo_eq_add_sub_joint]
/-- Conditional independence (Markov chain $U \leftrightarrow W \leftrightarrow V$) under $\mu$. -/
def IsCondIndep (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) : Prop := ∀ (a : α) (b : β) (c : γ),
    (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal * (μ.map W c).toReal =
      (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal * (μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal
/-- Definitional unfolding of `IsCondIndep`. -/
lemma isCondIndep_def (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    IsCondIndep μ U V W ↔ ∀ (a : α) (b : β) (c : γ),
      (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal * (μ.map W c).toReal =
        (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal *
          (μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal := Iff.rfl
private lemma pmf_map_equiv_apply {E₁ E₂ : Type*} (p : PMF E₁) (e : E₁ ≃ E₂) (y : E₂) :
    p.map e y = p (e.symm y) := by
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp
  · intro x hx; have hne : y ≠ e x := fun h ↦ hx (by rw [h, e.symm_apply_apply]); simp [hne]
private lemma pmf_map_triple_swap (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (a : α) (b : β) (c : γ) : μ.map (fun ω ↦ ((V ω, U ω), W ω)) ((b, a), c) =
      μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c) := by
  let e : (α × β) × γ ≃ (β × α) × γ := (Equiv.prodComm α β).prodCongr (Equiv.refl γ)
  change (μ.map (e ∘ fun ω ↦ ((U ω, V ω), W ω))) ((b, a), c) = _
  rw [← PMF.map_comp, pmf_map_equiv_apply]; rfl
/-- Conditional independence $U \leftrightarrow W \leftrightarrow V$ is symmetric in $U$ and $V$. -/
theorem IsCondIndep.symm {μ : PMF Ω} {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (h : IsCondIndep μ U V W) : IsCondIndep μ V U W := by
  intro b a c; rw [pmf_map_triple_swap]; exact (h a b c).trans (mul_comm _ _)
/-- Symmetry equivalence for `IsCondIndep`. -/
theorem isCondIndep_comm (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    IsCondIndep μ U V W ↔ IsCondIndep μ V U W := ⟨IsCondIndep.symm, IsCondIndep.symm⟩
/-- Pullback of `IsCondIndep` along a map $\pi : \Omega \to \Omega'$. -/
theorem isCondIndep_comp {Ω' : Type*} (μ : PMF Ω) (π : Ω → Ω')
    (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ)
    (h : IsCondIndep (μ.map π) U V W) : IsCondIndep μ (U ∘ π) (V ∘ π) (W ∘ π) := by
  intro a b c
  have h1 : (μ.map π).map (fun ω' ↦ ((U ω', V ω'), W ω')) =
      μ.map (fun ω ↦ (((U ∘ π) ω, (V ∘ π) ω), (W ∘ π) ω)) := by rw [PMF.map_comp]; rfl
  have h2 : (μ.map π).map W = μ.map (W ∘ π) := by rw [PMF.map_comp]
  have h3 : (μ.map π).map (fun ω' ↦ (U ω', W ω')) =
      μ.map (fun ω ↦ ((U ∘ π) ω, (W ∘ π) ω)) := by rw [PMF.map_comp]; rfl
  have h4 : (μ.map π).map (fun ω' ↦ (V ω', W ω')) =
      μ.map (fun ω ↦ ((V ∘ π) ω, (W ∘ π) ω)) := by rw [PMF.map_comp]; rfl
  simpa only [h1, h2, h3, h4] using h a b c
/-- Conditional probability form of the Markov chain $U \leftrightarrow W \leftrightarrow V$. -/
theorem IsCondIndep.condProb_eq {μ : PMF Ω} {U : Ω → α} {V : Ω → β} {W : Ω → γ}
    (h : IsCondIndep μ U V W) (a : α) (b : β) (c : γ)
    (hUW : (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal ≠ 0) (hW : (μ.map W c).toReal ≠ 0) :
    (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal /
        (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal =
      (μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal / (μ.map W c).toReal := by
  rw [div_eq_div_iff hUW hW]; exact (h a b c).trans (mul_comm _ _)
private lemma map_toReal_eq_toMeasure_real_preimage {E : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] (μ : PMF Ω) (f : Ω → E) (x : E) :
    (μ.map f x).toReal = μ.toMeasure.real (f ⁻¹' {x}) := by
  let _ : MeasurableSpace E := ⊤; have _ : DiscreteMeasurableSpace E := ⟨fun _ ↦ trivial⟩
  rw [Measure.real, ← (μ.map f).toMeasure_apply_singleton x (measurableSet_singleton x),
    ← PMF.toMeasure_map f μ Measurable.of_discrete,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton x)]
/-- **Characterization of conditional independence** by $I^\mu(U; V \mid W) = 0$. -/
theorem rvCondMutualInfo_eq_zero_iff [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    rvCondMutualInfo μ U V W = 0 ↔ IsCondIndep μ U V W := by
  let _ : MeasurableSpace Ω := ⊤; have _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace α := ⊤; have _ : DiscreteMeasurableSpace α := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace β := ⊤; have _ : DiscreteMeasurableSpace β := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace γ := ⊤; have _ : DiscreteMeasurableSpace γ := ⟨fun _ ↦ trivial⟩
  rw [rvCondMutualInfo_eq_condMutualInfoRVReal,
    InformationTheory.condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, isCondIndep_def]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ forall_congr' fun c ↦ ?_
  rw [map_toReal_eq_toMeasure_real_preimage μ (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c),
    map_toReal_eq_toMeasure_real_preimage μ W c,
    map_toReal_eq_toMeasure_real_preimage μ (fun ω ↦ (U ω, W ω)) (a, c),
    map_toReal_eq_toMeasure_real_preimage μ (fun ω ↦ (V ω, W ω)) (b, c),
    show (fun ω ↦ ((U ω, V ω), W ω)) ⁻¹' {((a, b), c)} =
      U ⁻¹' {a} ∩ (V ⁻¹' {b} ∩ W ⁻¹' {c}) by ext ω; simp [and_assoc],
    show (fun ω ↦ (U ω, W ω)) ⁻¹' {(a, c)} = U ⁻¹' {a} ∩ W ⁻¹' {c} by ext ω; simp,
    show (fun ω ↦ (V ω, W ω)) ⁻¹' {(b, c)} = V ⁻¹' {b} ∩ W ⁻¹' {c} by ext ω; simp]
/-- Under $U \leftrightarrow W \leftrightarrow V$, $H^\mu(U \mid V, W) = H^\mu(U \mid W)$. -/
theorem IsCondIndep.rvCondEntropy_eq [Fintype α] [Fintype β] [Fintype γ]
    {μ : PMF Ω} {U : Ω → α} {V : Ω → β} {W : Ω → γ} (h : IsCondIndep μ U V W) :
    rvCondEntropy μ U (fun ω ↦ (V ω, W ω)) = rvCondEntropy μ U W := by
  have h0 := (rvCondMutualInfo_eq_zero_iff μ U V W).2 h
  rw [rvCondMutualInfo] at h0; linarith
/-- Chain rule for conditional mutual information on the first argument. -/
theorem rvCondMutualInfo_prod_left [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : PMF Ω) (U₁ : Ω → α) (U₂ : Ω → δ) (V : Ω → β) (W : Ω → γ) :
    rvCondMutualInfo μ (fun ω ↦ (U₁ ω, U₂ ω)) V W =
      rvCondMutualInfo μ U₂ V W + rvCondMutualInfo μ U₁ V (fun ω ↦ (U₂ ω, W ω)) := by
  have hassoc : rvCondEntropy μ U₁ (fun ω ↦ (U₂ ω, (V ω, W ω))) =
      rvCondEntropy μ U₁ (fun ω ↦ (V ω, (U₂ ω, W ω))) := by
    let e : (δ × (β × γ)) ≃ (β × (δ × γ)) := (Equiv.prodAssoc δ β γ).symm.trans
        (((Equiv.prodComm δ β).prodCongr (Equiv.refl γ)).trans (Equiv.prodAssoc β δ γ))
    change _ = rvCondEntropy μ U₁ (e ∘ fun ω ↦ (U₂ ω, (V ω, W ω)))
    exact (rvCondEntropy_comp_equiv_right μ U₁ _ e).symm
  rw [rvCondMutualInfo, rvCondMutualInfo, rvCondMutualInfo, rvCondEntropy_prod_left,
    rvCondEntropy_prod_left, hassoc]; ring
/-- Adding a deterministic function $f(U, W)$ to the first part preserves `rvCondMutualInfo`. -/
theorem rvCondMutualInfo_fun_left_eq [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (f : α × γ → δ) :
    rvCondMutualInfo μ (fun ω ↦ (U ω, f (U ω, W ω))) V W = rvCondMutualInfo μ U V W := by
  have hswap : rvCondMutualInfo μ (fun ω ↦ (U ω, f (U ω, W ω))) V W =
      rvCondMutualInfo μ (fun ω ↦ (f (U ω, W ω), U ω)) V W := by
    rw [rvCondMutualInfo, rvCondMutualInfo]
    change rvCondEntropy μ (Equiv.prodComm δ α ∘ fun ω ↦ (f (U ω, W ω), U ω)) W -
      rvCondEntropy μ (Equiv.prodComm δ α ∘ fun ω ↦ (f (U ω, W ω), U ω)) (fun ω ↦ (V ω, W ω)) = _
    rw [rvCondEntropy_comp_equiv_left, rvCondEntropy_comp_equiv_left]
  have hdet1 : rvCondEntropy μ (fun ω ↦ f (U ω, W ω)) (fun ω ↦ (U ω, W ω)) = 0 :=
    rvCondEntropy_comp_self μ f (fun ω ↦ (U ω, W ω))
  have hdet2 : rvCondEntropy μ (fun ω ↦ f (U ω, W ω)) (fun ω ↦ (V ω, (U ω, W ω))) = 0 :=
    rvCondEntropy_comp_self μ (fun p : β × (α × γ) ↦ f p.2) (fun ω ↦ (V ω, (U ω, W ω)))
  have hdet : rvCondMutualInfo μ (fun ω ↦ f (U ω, W ω)) V (fun ω ↦ (U ω, W ω)) = 0 := by
    rw [rvCondMutualInfo, hdet1, hdet2, sub_self]
  rw [hswap, rvCondMutualInfo_prod_left, hdet, add_zero]
/-- Under Markov chain $U \leftrightarrow (T, W) \leftrightarrow V$, $U$ drops from $I^\mu$. -/
theorem rvCondMutualInfo_prod_eq_of_isCondIndep [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {μ : PMF Ω} {U : Ω → α} {T : Ω → δ} {V : Ω → β} {W : Ω → γ}
    (h : IsCondIndep μ U V (fun ω ↦ (T ω, W ω))) :
    rvCondMutualInfo μ (fun ω ↦ (U ω, T ω)) V W = rvCondMutualInfo μ T V W := by
  rw [rvCondMutualInfo_prod_left, (rvCondMutualInfo_eq_zero_iff μ U V (fun ω ↦ (T ω, W ω))).2 h,
    add_zero]
/-- **Conditional data-processing inequality** for `rvCondMutualInfo`. -/
theorem rvCondMutualInfo_le_of_isCondIndep [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    {μ : PMF Ω} {U : Ω → α} {T : Ω → δ} {V : Ω → β} {W : Ω → γ}
    (h : IsCondIndep μ U V (fun ω ↦ (T ω, W ω))) :
    rvCondMutualInfo μ U V W ≤ rvCondMutualInfo μ T V W := by
  rw [← rvCondMutualInfo_prod_eq_of_isCondIndep h]
  have hswap : rvCondMutualInfo μ (fun ω ↦ (U ω, T ω)) V W =
      rvCondMutualInfo μ (fun ω ↦ (T ω, U ω)) V W := by
    rw [rvCondMutualInfo, rvCondMutualInfo]
    change rvCondEntropy μ (Equiv.prodComm δ α ∘ fun ω ↦ (T ω, U ω)) W -
      rvCondEntropy μ (Equiv.prodComm δ α ∘ fun ω ↦ (T ω, U ω)) (fun ω ↦ (V ω, W ω)) = _
    rw [rvCondEntropy_comp_equiv_left, rvCondEntropy_comp_equiv_left]
  rw [hswap, rvCondMutualInfo_prod_left]
  linarith [rvCondMutualInfo_nonneg μ T V (fun ω ↦ (U ω, W ω))]
private lemma pmf_map_snd_toReal {E₁ E₂ : Type*} [Fintype E₁]
    (p : PMF (E₁ × E₂)) (y : E₂) : (p.map Prod.snd y).toReal = ∑ x : E₁, (p (x, y)).toReal := by
  rw [PMF.map_snd_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top (x, y)]
private lemma pmf_map_triple_marginal_fst [Fintype β]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (a : α) (c : γ) :
    (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal =
      ∑ b : β, (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal := by
  let e : (α × β) × γ ≃ β × (α × γ) :=
    ⟨fun p ↦ (p.1.2, (p.1.1, p.2)), fun q ↦ ((q.2.1, q.1), q.2.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hmap : μ.map (fun ω ↦ (U ω, W ω)) =
      ((μ.map (fun ω ↦ ((U ω, V ω), W ω))).map e).map Prod.snd := by
    rw [PMF.map_comp, PMF.map_comp]; rfl
  rw [hmap, pmf_map_snd_toReal]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmf_map_equiv_apply]; rfl
private lemma pmf_map_triple_marginal_snd [Fintype α]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) (b : β) (c : γ) :
    (μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal =
      ∑ a : α, (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal := by
  rw [pmf_map_triple_marginal_fst μ V U W b c]
  exact Finset.sum_congr rfl fun a _ ↦ congrArg ENNReal.toReal (pmf_map_triple_swap μ U V W a b c)
private lemma pmf_map_pair_marginal_snd [Fintype α] (μ : PMF Ω) (U : Ω → α) (W : Ω → γ) (c : γ) :
    (μ.map W c).toReal = ∑ a : α, (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal := by
  have hmap : μ.map W = (μ.map (fun ω ↦ (U ω, W ω))).map Prod.snd := by rw [PMF.map_comp]; rfl
  rw [hmap, pmf_map_snd_toReal]
/-- Factorization criterion for conditional independence `IsCondIndep`. -/
theorem isCondIndep_of_factor [Finite α] [Finite β] (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (f₁ : α → γ → ℝ) (f₂ : β → γ → ℝ) (hfac : ∀ a b c,
      (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal = f₁ a c * f₂ b c) :
    IsCondIndep μ U V W := by
  let _ := Fintype.ofFinite α; let _ := Fintype.ofFinite β; intro a b c
  have hUW : ∀ a' : α, (μ.map (fun ω ↦ (U ω, W ω)) (a', c)).toReal =
      f₁ a' c * ∑ b' : β, f₂ b' c := fun a' ↦ by
    rw [pmf_map_triple_marginal_fst μ U V W a' c]; simp_rw [hfac a' _ c, ← Finset.mul_sum]
  have hVW : (μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal = (∑ a' : α, f₁ a' c) * f₂ b c := by
    rw [pmf_map_triple_marginal_snd μ U V W b c]; simp_rw [hfac _ b c, ← Finset.sum_mul]
  have hW : (μ.map W c).toReal = (∑ a' : α, f₁ a' c) * (∑ b' : β, f₂ b' c) := by
    rw [pmf_map_pair_marginal_snd μ U W c]; simp_rw [hUW, ← Finset.sum_mul]
  rw [hfac a b c, hW, hUW a, hVW]; ring
/-- Explicit log-ratio expectation formula for conditional mutual information. -/
theorem rvCondMutualInfo_eq_sum_log [Fintype α] [Fintype β] [Fintype γ]
    (μ : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ) :
    rvCondMutualInfo μ U V W = ∑ a : α, ∑ b : β, ∑ c : γ,
        (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal *
          Real.log (((μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal /
            (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal) /
            ((μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal / (μ.map W c).toReal)) := by
  rw [rvCondMutualInfo_eq_condEntropy_add_sub, rvCondEntropy, rvCondEntropy, rvCondEntropy,
    rvEntropy, rvEntropy, rvEntropy, rvEntropy, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
    InformationTheory.pmfShannonEntropyReal_def]
  let p := fun a b c ↦ (μ.map (fun ω ↦ ((U ω, V ω), W ω)) ((a, b), c)).toReal
  let pUW := fun a c ↦ (μ.map (fun ω ↦ (U ω, W ω)) (a, c)).toReal
  let pVW := fun b c ↦ (μ.map (fun ω ↦ (V ω, W ω)) (b, c)).toReal
  let pW := fun c ↦ (μ.map W c).toReal
  have hUW_sum : ∀ a c, Real.negMulLog (pUW a c) = ∑ b : β, p a b c * (-Real.log (pUW a c)) := by
    intro a c; rw [Real.negMulLog, ← Finset.sum_mul, ← pmf_map_triple_marginal_fst]; ring
  have hVW_sum : ∀ b c, Real.negMulLog (pVW b c) = ∑ a : α, p a b c * (-Real.log (pVW b c)) := by
    intro b c; rw [Real.negMulLog, ← Finset.sum_mul, ← pmf_map_triple_marginal_snd]; ring
  have hW_sum : ∀ c, Real.negMulLog (pW c) = ∑ a : α, ∑ b : β, p a b c * (-Real.log (pW c)) := by
    intro c
    have hpW : pW c = ∑ a : α, ∑ b : β, p a b c := by
      dsimp only [pW, p]; rw [pmf_map_pair_marginal_snd μ U W c]
      exact Finset.sum_congr rfl fun a _ ↦ pmf_map_triple_marginal_fst μ U V W a c
    rw [Real.negMulLog, hpW]; simp_rw [← Finset.sum_mul]; ring
  have h1 : (∑ x : α × γ, Real.negMulLog (pUW x.1 x.2)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pUW a c)) := by
    rw [Fintype.sum_prod_type]; simp_rw [hUW_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h2 : (∑ x : β × γ, Real.negMulLog (pVW x.1 x.2)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pVW b c)) := by
    rw [Fintype.sum_prod_type]; simp_rw [hVW_sum]; rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun c _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h3 : (∑ c : γ, Real.negMulLog (pW c)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pW c)) := by
    simp_rw [hW_sum]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
  have h4 : (∑ x : (α × β) × γ, Real.negMulLog (p x.1.1 x.1.2 x.2)) =
      ∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (p a b c)) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
      Finset.sum_congr rfl fun c _ ↦ by rw [Real.negMulLog]; ring
  change (∑ x : α × γ, Real.negMulLog (pUW x.1 x.2)) - (∑ c : γ, Real.negMulLog (pW c)) +
      ((∑ x : β × γ, Real.negMulLog (pVW x.1 x.2)) - (∑ c : γ, Real.negMulLog (pW c))) -
      ((∑ x : (α × β) × γ, Real.negMulLog (p x.1.1 x.1.2 x.2)) - (∑ c : γ, Real.negMulLog (pW c))) =
      ∑ a : α, ∑ b : β, ∑ c : γ, p a b c * Real.log ((p a b c / pUW a c) / (pVW b c / pW c))
  rw [h1, h2, h3, h4]
  have hcombine : (∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pUW a c))) -
        (∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pW c))) +
      ((∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pVW b c))) -
        (∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pW c)))) -
      ((∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (p a b c))) -
        (∑ a : α, ∑ b : β, ∑ c : γ, p a b c * (-Real.log (pW c)))) =
      ∑ a : α, ∑ b : β, ∑ c : γ, (p a b c * (-Real.log (pUW a c)) - p a b c * (-Real.log (pW c)) +
          (p a b c * (-Real.log (pVW b c)) - p a b c * (-Real.log (pW c))) -
          (p a b c * (-Real.log (p a b c)) - p a b c * (-Real.log (pW c)))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hcombine]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hp : p a b c = 0
  · simp [hp]
  · have hp_pos : 0 < p a b c := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp)
    have hUW_pos : 0 < pUW a c := lt_of_lt_of_le hp_pos <| by
      dsimp only [pUW, p]; rw [pmf_map_triple_marginal_fst μ U V W a c]
      exact Finset.single_le_sum (f := fun b' ↦ p a b' c) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ b)
    have hVW_pos : 0 < pVW b c := lt_of_lt_of_le hp_pos <| by
      dsimp only [pVW, p]; rw [pmf_map_triple_marginal_snd μ U V W b c]
      exact Finset.single_le_sum (f := fun a' ↦ p a' b c) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ a)
    have hW_pos : 0 < pW c := lt_of_lt_of_le hUW_pos <| by
      dsimp only [pW, pUW]; rw [pmf_map_pair_marginal_snd μ U W c]
      exact Finset.single_le_sum (f := fun a' ↦ pUW a' c) (fun _ _ ↦ ENNReal.toReal_nonneg)
        (Finset.mem_univ a)
    rw [Real.log_div (div_pos hp_pos hUW_pos).ne' (div_pos hVW_pos hW_pos).ne',
      Real.log_div hp_pos.ne' hUW_pos.ne', Real.log_div hVW_pos.ne' hW_pos.ne']; ring
/-- **$n$-step conditional entropy chain rule** across prefix histories. -/
theorem rvCondEntropy_pi_left [Fintype β] [Fintype γ] {n : ℕ}
    (μ : PMF Ω) (Y : Ω → (Fin n → β)) (W : Ω → γ) : rvCondEntropy μ Y W =
      ∑ t : Fin n, rvCondEntropy μ (fun ω ↦ Y ω t) (fun ω ↦ (histBefore t (Y ω), W ω)) := by
  induction n with
  | zero =>
    have hY : Y = fun _ ↦ Fin.elim0 := funext fun ω ↦ funext fun i ↦ Fin.elim0 i
    rw [hY, rvCondEntropy_const_left, Finset.univ_eq_empty, Finset.sum_empty]
  | succ m ih =>
    let e : (Fin (m + 1) → β) ≃ β × (Fin m → β) := (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ β)).symm
    have he : e ∘ Y = fun ω ↦ (Y ω (Fin.last m), Fin.init (Y ω)) := by
      ext ω : 1; exact Prod.ext rfl (by ext j; rfl)
    rw [← rvCondEntropy_comp_equiv_left μ Y W e, he, rvCondEntropy_prod_left,
      ih (fun ω ↦ Fin.init (Y ω)), Fin.sum_univ_castSucc]
    simp only [histBefore_last, histBefore_castSucc]; rfl
/-- **$n$-step mutual information chain rule** across prefix histories. -/
theorem rvMutualInfo_pi_right [Fintype α] [Fintype β] {n : ℕ}
    (μ : PMF Ω) (U : Ω → α) (Y : Ω → (Fin n → β)) : rvMutualInfo μ U Y =
      ∑ t : Fin n, rvCondMutualInfo μ U (fun ω ↦ Y ω t) (fun ω ↦ histBefore t (Y ω)) := by
  rw [rvMutualInfo_comm, rvMutualInfo,
     ← rvCondEntropy_const_right μ Y (), rvCondEntropy_pi_left μ Y (fun _ ↦ ()),
    rvCondEntropy_pi_left μ Y U, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [rvCondMutualInfo_comm, rvCondMutualInfo]; congr 1
  · exact rvCondEntropy_comp_equiv_right μ (fun ω ↦ Y ω t) (fun ω ↦ histBefore t (Y ω))
      (Equiv.prodPUnit (Fin t.1 → β)).symm
  · exact rvCondEntropy_comp_equiv_right μ (fun ω ↦ Y ω t) (fun ω ↦ (U ω, histBefore t (Y ω)))
      (Equiv.prodComm α (Fin t.1 → β))
end InformationFoundations
/-! ## Section II-B: POMDP Model, Randomized Strategies, and Trajectory Laws -/
section POMDPModel
variable {X A Y : Type*}
/-- Finite-horizon partially observable Markov decision process (POMDP) over state space $X$. -/
structure POMDP (X A Y : Type*) where
  /-- Initial state distribution $\mathbf{P}_{X_1}$. -/
  initLaw : PMF X
  /-- State transition kernel $S_{t+1}(\cdot \mid x_t, a_t)$. -/
  transKernel : ℕ → X → A → PMF X
  /-- Observation kernel $Q_t(\cdot \mid x_t, a_t)$. -/
  obsKernel : ℕ → X → A → PMF Y
  /-- Non-negative stage cost $\gamma_t(x_t, a_t)$. -/
  stageCost : ℕ → X → A → ℝ
  /-- Non-negativity of the stage cost $\gamma_t(x_t, a_t) \ge 0$. -/
  stageCost_nonneg : ∀ t x a, 0 ≤ stageCost t x a
/-- Additive horizon-$n$ total cost $c_n(a^n, x^n) = \sum_{t=1}^n \gamma_t(x_t, a_t)$. -/
def POMDP.totalCost (M : POMDP X A Y) (n : ℕ) (a : Fin n → A) (x : Fin n → X) : ℝ :=
  ∑ t : Fin n, M.stageCost t.1 (x t) (a t)
/-- Definitional unfolding of `POMDP.totalCost`. -/
lemma POMDP.totalCost_def (M : POMDP X A Y) (n : ℕ) (a : Fin n → A) (x : Fin n → X) :
    M.totalCost n a x = ∑ t : Fin n, M.stageCost t.1 (x t) (a t) := rfl
/-- The additive total cost $c_n(a^n, x^n)$ is non-negative. -/
theorem POMDP.totalCost_nonneg (M : POMDP X A Y) (n : ℕ) (a : Fin n → A) (x : Fin n → X) :
    0 ≤ M.totalCost n a x := Finset.sum_nonneg fun t _ ↦ M.stageCost_nonneg t.1 (x t) (a t)
/-- Horizon-$n$ POMDP trajectory $(x^n, a^n, y^n) \in X^n \times A^n \times Y^n$. -/
abbrev Traj (X A Y : Type*) (n : ℕ) : Type _ := (Fin n → X) × (Fin n → A) × (Fin n → Y)
/-- The unique empty trajectory of horizon $0$. -/
def emptyTraj : Traj X A Y 0 := (Fin.elim0, Fin.elim0, Fin.elim0)
private lemma traj_zero_eq_emptyTraj (ω : Traj X A Y 0) : ω = emptyTraj := by
  rcases ω with ⟨x, a, y⟩; exact Prod.ext (funext fun i ↦ Fin.elim0 i)
    (Prod.ext (funext fun i ↦ Fin.elim0 i) (funext fun i ↦ Fin.elim0 i))
/-- Append a single step $(x_{n+1}, a_{n+1}, y_{n+1})$ to a horizon-$n$ trajectory. -/
def snocTraj {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y) : Traj X A Y (n + 1) :=
  (Fin.snoc ω.1 x_cur, Fin.snoc ω.2.1 a_cur, Fin.snoc ω.2.2 y_cur)
lemma snocTraj_def {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y) :
    snocTraj ω x_cur a_cur y_cur =
      (Fin.snoc ω.1 x_cur, Fin.snoc ω.2.1 a_cur, Fin.snoc ω.2.2 y_cur) := rfl
/-- Truncate the final step of a horizon-$(n+1)$ trajectory. -/
def initTraj {n : ℕ} (ω : Traj X A Y (n + 1)) : Traj X A Y n :=
  (Fin.init ω.1, Fin.init ω.2.1, Fin.init ω.2.2)
/-- Truncate a horizon-$n$ trajectory to its prefix of length $k \le n$. -/
def takePrefixTraj {n : ℕ} (k : ℕ) (hk : k ≤ n) (ω : Traj X A Y n) : Traj X A Y k :=
  (takePrefix k hk ω.1, takePrefix k hk ω.2.1, takePrefix k hk ω.2.2)
@[simp] lemma initTraj_snocTraj {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y) :
    initTraj (snocTraj ω x_cur a_cur y_cur) = ω := by
  rcases ω with ⟨x, a, y⟩; simp [initTraj, snocTraj]
@[simp] lemma snocTraj_initTraj {n : ℕ} (ω : Traj X A Y (n + 1)) :
    snocTraj (initTraj ω) (ω.1 (Fin.last n)) (ω.2.1 (Fin.last n)) (ω.2.2 (Fin.last n)) = ω := by
  rcases ω with ⟨x, a, y⟩; simp [initTraj, snocTraj]
@[simp] lemma snocTraj_last_state {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y) :
    (snocTraj ω x_cur a_cur y_cur).1 (Fin.last n) = x_cur := by simp [snocTraj]
@[simp] lemma snocTraj_last_action {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y) :
    (snocTraj ω x_cur a_cur y_cur).2.1 (Fin.last n) = a_cur := by simp [snocTraj]
@[simp] lemma snocTraj_last_obs {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y) :
    (snocTraj ω x_cur a_cur y_cur).2.2 (Fin.last n) = y_cur := by simp [snocTraj]
private lemma snocTraj_eq_iff {n : ℕ} (ω : Traj X A Y n) (x_cur : X) (a_cur : A) (y_cur : Y)
    (ω' : Traj X A Y (n + 1)) :
    snocTraj ω x_cur a_cur y_cur = ω' ↔ ω = initTraj ω' ∧ x_cur = ω'.1 (Fin.last n) ∧
        a_cur = ω'.2.1 (Fin.last n) ∧ y_cur = ω'.2.2 (Fin.last n) :=
  ⟨by rintro rfl; simp, by rintro ⟨rfl, rfl, rfl, rfl⟩; exact snocTraj_initTraj ω'⟩
@[simp] lemma takePrefixTraj_self {n : ℕ} (ω : Traj X A Y n) : takePrefixTraj n le_rfl ω = ω := rfl
lemma takePrefixTraj_step {k n : ℕ} (hk : k ≤ n) (ω : Traj X A Y (n + 1)) :
    takePrefixTraj k (Nat.le_succ_of_le hk) ω = takePrefixTraj k hk (initTraj ω) := rfl
/-- Horizon-$n$ randomized control strategy. -/
abbrev RandStrategy (A Y : Type*) (n : ℕ) : Type _ :=
  ∀ t : Fin n, (Fin t.1 → A) → (Fin t.1 → Y) → PMF A
/-- Restrict a horizon-$n$ randomized strategy to its prefix of length $k \le n$. -/
def prefixRandStrategy {k n : ℕ} (hk : k ≤ n) (P : RandStrategy A Y n) : RandStrategy A Y k :=
  fun t a_bf y_bf ↦ P ⟨t.1, t.2.trans_le hk⟩ a_bf y_bf
/-- Restrict a horizon-$(n+1)$ randomized strategy to the first $n$ steps. -/
def initRandStrategy {n : ℕ} (P : RandStrategy A Y (n + 1)) : RandStrategy A Y n :=
  fun t a_bf y_bf ↦ P t.castSucc a_bf y_bf
@[simp] lemma prefixRandStrategy_self {n : ℕ} (P : RandStrategy A Y n) :
    prefixRandStrategy le_rfl P = P := rfl
@[simp] lemma prefixRandStrategy_initRandStrategy {k n : ℕ} (hk : k ≤ n)
    (P : RandStrategy A Y (n + 1)) :
    prefixRandStrategy hk (initRandStrategy P) = prefixRandStrategy (Nat.le_succ_of_le hk) P := rfl
/-- Joint distribution of $((X^n, A^n, Y^n), X_{n+1})$ under POMDP $M$ and strategy $P$. -/
def trajWithNextPMF (M : POMDP X A Y) : ∀ (n : ℕ), RandStrategy A Y n → PMF (Traj X A Y n × X)
  | 0, _ => M.initLaw.map fun x₁ ↦ (emptyTraj, x₁)
  | n + 1, P => (trajWithNextPMF M n (initRandStrategy P)).bind fun ⟨ω, x_cur⟩ ↦
      (P (Fin.last n) ω.2.1 ω.2.2).bind fun a_cur ↦ (M.obsKernel n x_cur a_cur).bind fun y_cur ↦
          (M.transKernel n x_cur a_cur).map fun x_next ↦ (snocTraj ω x_cur a_cur y_cur, x_next)
lemma trajWithNextPMF_succ_def (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y (n + 1)) :
    trajWithNextPMF M (n + 1) P = (trajWithNextPMF M n (initRandStrategy P)).bind fun ⟨ω, x_cur⟩ ↦
      (P (Fin.last n) ω.2.1 ω.2.2).bind fun a_cur ↦ (M.obsKernel n x_cur a_cur).bind fun y_cur ↦
          (M.transKernel n x_cur a_cur).map fun x_next ↦
            (snocTraj ω x_cur a_cur y_cur, x_next) := rfl
/-- Joint trajectory distribution $\mathbf{P}^P_{X^n, A^n, Y^n}$ under $M$ and $P$. -/
def trajPMF (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : PMF (Traj X A Y n) :=
  (trajWithNextPMF M n P).map Prod.fst
/-- Definitional unfolding of `trajPMF`. -/
lemma trajPMF_def (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    trajPMF M n P = (trajWithNextPMF M n P).map Prod.fst := rfl
/-- At horizon $0$, `trajWithNextPMF M 0 P (ω, x₁)` equals `M.initLaw x₁`. -/
@[simp] theorem trajWithNextPMF_zero_apply (M : POMDP X A Y) (P : RandStrategy A Y 0)
    (ω : Traj X A Y 0) (x₁ : X) : trajWithNextPMF M 0 P (ω, x₁) = M.initLaw x₁ := by
  rw [traj_zero_eq_emptyTraj ω, trajWithNextPMF, PMF.map_apply, tsum_eq_single x₁]
  · simp
  · intro x' hx'; simp [Ne.symm hx']
/-- One-step recurrence for `trajWithNextPMF` at horizon $n + 1$. -/
theorem trajWithNextPMF_succ_apply (M : POMDP X A Y) (n : ℕ)
    (P : RandStrategy A Y (n + 1)) (ω : Traj X A Y (n + 1)) (x_next : X) :
    trajWithNextPMF M (n + 1) P (ω, x_next) =
      trajWithNextPMF M n (initRandStrategy P) (initTraj ω, ω.1 (Fin.last n)) *
        P (Fin.last n) (Fin.init ω.2.1) (Fin.init ω.2.2) (ω.2.1 (Fin.last n)) *
        M.obsKernel n (ω.1 (Fin.last n)) (ω.2.1 (Fin.last n)) (ω.2.2 (Fin.last n)) *
        M.transKernel n (ω.1 (Fin.last n)) (ω.2.1 (Fin.last n)) x_next := by
  rw [trajWithNextPMF, PMF.bind_apply, tsum_eq_single (initTraj ω, ω.1 (Fin.last n))]
  · dsimp only; rw [PMF.bind_apply, tsum_eq_single (ω.2.1 (Fin.last n))]
    · rw [PMF.bind_apply, tsum_eq_single (ω.2.2 (Fin.last n))]
      · rw [PMF.map_apply, tsum_eq_single x_next]
        · rw [snocTraj_initTraj, ite_eq_left rfl]; simp only [initTraj, mul_assoc]
        · intro x' hx'; simp [Ne.symm hx']
      · intro y' hy'; rw [PMF.map_apply, tsum_eq_zero_iff.2]
        · simp
        · intro x'; have hne : (ω, x_next) ≠
              (snocTraj (initTraj ω) (ω.1 (Fin.last n)) (ω.2.1 (Fin.last n)) y', x') := fun h ↦
            hy' ((snocTraj_eq_iff _ _ _ _ _).1 (Prod.ext_iff.1 h).1.symm).2.2.2
          simp [hne]
    · intro a' ha'; rw [PMF.bind_apply, tsum_eq_zero_iff.2]
      · simp
      · intro y'; rw [PMF.map_apply, tsum_eq_zero_iff.2]
        · simp
        · intro x'
          have hne : (ω, x_next) ≠ (snocTraj (initTraj ω) (ω.1 (Fin.last n)) a' y', x') := fun h ↦
            ha' ((snocTraj_eq_iff _ _ _ _ _).1 (Prod.ext_iff.1 h).1.symm).2.2.1
          simp [hne]
  · rintro ⟨ω₀, x₀⟩ hzx; dsimp only; rw [PMF.bind_apply, tsum_eq_zero_iff.2]
    · simp
    · intro a'; rw [PMF.bind_apply, tsum_eq_zero_iff.2]
      · simp
      · intro y'; rw [PMF.map_apply, tsum_eq_zero_iff.2]
        · simp
        · intro x'
          have hne : (ω, x_next) ≠ (snocTraj ω₀ x₀ a' y', x') := fun h ↦ by
            have h1 := (snocTraj_eq_iff _ _ _ _ _).1 (Prod.ext_iff.1 h).1.symm
            exact hzx (Prod.ext h1.1 h1.2.1)
          simp [hne]
/-- Action-selection likelihood weight. -/
def strategyWeight {n : ℕ} (P : RandStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) : ℝ≥0∞ :=
  ∏ t : Fin n, P t (histBefore t a) (histBefore t y) (a t)
/-- Definitional unfolding of `strategyWeight`. -/
lemma strategyWeight_def {n : ℕ} (P : RandStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    strategyWeight P a y = ∏ t : Fin n, P t (histBefore t a) (histBefore t y) (a t) := rfl
@[simp] lemma strategyWeight_zero (P : RandStrategy A Y 0) (a : Fin 0 → A) (y : Fin 0 → Y) :
    strategyWeight P a y = 1 := by simp [strategyWeight]
lemma strategyWeight_succ {n : ℕ} (P : RandStrategy A Y (n + 1))
    (a : Fin (n + 1) → A) (y : Fin (n + 1) → Y) :
    strategyWeight P a y = strategyWeight (initRandStrategy P) (Fin.init a) (Fin.init y) *
        P (Fin.last n) (Fin.init a) (Fin.init y) (a (Fin.last n)) := by
  rw [strategyWeight, Fin.prod_univ_castSucc, histBefore_last, histBefore_last]; rfl
/-- Strategy-independent environment likelihood factor (including terminal state $x_{n+1}$). -/
def envLikelihoodWithNext (M : POMDP X A Y) :
    ∀ (n : ℕ), (Fin n → X) → (Fin n → A) → (Fin n → Y) → X → ℝ≥0∞
  | 0, _, _, _, x_next => M.initLaw x_next
  | n + 1, x, a, y, x_next =>
    envLikelihoodWithNext M n (Fin.init x) (Fin.init a) (Fin.init y) (x (Fin.last n)) *
      M.obsKernel n (x (Fin.last n)) (a (Fin.last n)) (y (Fin.last n)) *
      M.transKernel n (x (Fin.last n)) (a (Fin.last n)) x_next
@[simp] lemma envLikelihoodWithNext_zero (M : POMDP X A Y)
    (x : Fin 0 → X) (a : Fin 0 → A) (y : Fin 0 → Y) (x_next : X) :
    envLikelihoodWithNext M 0 x a y x_next = M.initLaw x_next := rfl
lemma envLikelihoodWithNext_succ (M : POMDP X A Y) (n : ℕ)
    (x : Fin (n + 1) → X) (a : Fin (n + 1) → A) (y : Fin (n + 1) → Y) (x_next : X) :
    envLikelihoodWithNext M (n + 1) x a y x_next =
      envLikelihoodWithNext M n (Fin.init x) (Fin.init a) (Fin.init y) (x (Fin.last n)) *
        M.obsKernel n (x (Fin.last n)) (a (Fin.last n)) (y (Fin.last n)) *
        M.transKernel n (x (Fin.last n)) (a (Fin.last n)) x_next := rfl
/-- Strategy-independent environment likelihood factor on $(x^n, a^n, y^n)$. -/
def envLikelihood (M : POMDP X A Y) (n : ℕ)
    (x : Fin n → X) (a : Fin n → A) (y : Fin n → Y) : ℝ≥0∞ :=
  ∑' x_next : X, envLikelihoodWithNext M n x a y x_next
/-- Definitional unfolding of `envLikelihood`. -/
lemma envLikelihood_def (M : POMDP X A Y) (n : ℕ) (x : Fin n → X) (a : Fin n → A) (y : Fin n → Y) :
    envLikelihood M n x a y = ∑' x_next : X, envLikelihoodWithNext M n x a y x_next := rfl
/-- On a finite state space $X$, `envLikelihood` is the finite sum over $X$. -/
lemma envLikelihood_eq_sum [Fintype X] (M : POMDP X A Y) (n : ℕ)
    (x : Fin n → X) (a : Fin n → A) (y : Fin n → Y) :
    envLikelihood M n x a y = ∑ x_next : X, envLikelihoodWithNext M n x a y x_next := tsum_fintype _
@[simp] lemma envLikelihood_zero (M : POMDP X A Y)
    (x : Fin 0 → X) (a : Fin 0 → A) (y : Fin 0 → Y) : envLikelihood M 0 x a y = 1 :=
  M.initLaw.tsum_coe
theorem envLikelihood_succ (M : POMDP X A Y) (n : ℕ)
    (x : Fin (n + 1) → X) (a : Fin (n + 1) → A) (y : Fin (n + 1) → Y) :
    envLikelihood M (n + 1) x a y =
      envLikelihoodWithNext M n (Fin.init x) (Fin.init a) (Fin.init y) (x (Fin.last n)) *
        M.obsKernel n (x (Fin.last n)) (a (Fin.last n)) (y (Fin.last n)) := by
  rw [envLikelihood]; simp only [envLikelihoodWithNext, ENNReal.tsum_mul_left,
    (M.transKernel n (x (Fin.last n)) (a (Fin.last n))).tsum_coe, mul_one]
/-- **Product factorization of `trajWithNextPMF`** into strategy and environment weights. -/
theorem trajWithNextPMF_apply (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n)
    (ω : Traj X A Y n) (x_next : X) : trajWithNextPMF M n P (ω, x_next) =
      strategyWeight P ω.2.1 ω.2.2 * envLikelihoodWithNext M n ω.1 ω.2.1 ω.2.2 x_next := by
  induction n generalizing x_next with
  | zero => rw [trajWithNextPMF_zero_apply, strategyWeight_zero, envLikelihoodWithNext, one_mul]
  | succ m ih =>
    rw [trajWithNextPMF_succ_apply, ih, strategyWeight_succ, envLikelihoodWithNext]
    simp only [initTraj, mul_assoc, mul_left_comm]
/-- **Product factorization of `trajPMF`** into `strategyWeight` and `envLikelihood`. -/
theorem trajPMF_apply (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (ω : Traj X A Y n) :
    trajPMF M n P ω = strategyWeight P ω.2.1 ω.2.2 * envLikelihood M n ω.1 ω.2.1 ω.2.2 := by
  rw [trajPMF, PMF.map_fst_apply]
  simp_rw [trajWithNextPMF_apply, ENNReal.tsum_mul_left, ← envLikelihood_def]
private lemma pmf_map_const {E₁ E₂ : Type*} (p : PMF E₁) (c : E₂) :
    p.map (fun _ ↦ c) = PMF.pure c := by
  ext y; rw [PMF.map_apply, PMF.pure_apply]
  by_cases h : y = c
  · subst h; simp [p.tsum_coe]
  · simp [h]
/-- Projecting `trajWithNextPMF M (n + 1) P` to the first $n$ steps and $X_{n+1}$. -/
theorem trajWithNextPMF_map_init (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y (n + 1)) :
    (trajWithNextPMF M (n + 1) P).map (fun z ↦ (initTraj z.1, z.1.1 (Fin.last n))) =
      trajWithNextPMF M n (initRandStrategy P) := by
  rw [trajWithNextPMF, PMF.map_bind]
  have hinner : (fun x : Traj X A Y n × X ↦ PMF.map (fun z ↦ (initTraj z.1, z.1.1 (Fin.last n)))
        ((P (Fin.last n) x.1.2.1 x.1.2.2).bind fun a_cur ↦
          (M.obsKernel n x.2 a_cur).bind fun y_cur ↦ (M.transKernel n x.2 a_cur).map fun x_next ↦
              (snocTraj x.1 x.2 a_cur y_cur, x_next))) = PMF.pure := by
    funext ⟨ω, x_cur⟩
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, initTraj_snocTraj,
      snocTraj_last_state, pmf_map_const, PMF.bind_const]
  rw [hinner, PMF.bind_pure]
/-- Projecting `trajPMF M (n + 1) P` to the first $n$ steps via `initTraj`. -/
@[simp] theorem trajPMF_map_initTraj (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y (n + 1)) :
    (trajPMF M (n + 1) P).map initTraj = trajPMF M n (initRandStrategy P) := by
  rw [trajPMF, PMF.map_comp, show (initTraj ∘ Prod.fst : Traj X A Y (n + 1) × X → Traj X A Y n) =
      Prod.fst ∘ (fun z : Traj X A Y (n + 1) × X ↦ (initTraj z.1, z.1.1 (Fin.last n))) from rfl,
    ← PMF.map_comp, trajWithNextPMF_map_init, ← trajPMF]
/-- **Prefix marginal theorem** for `trajPMF` under `takePrefixTraj`. -/
@[simp] theorem trajPMF_map_takePrefixTraj (M : POMDP X A Y) {k n : ℕ} (hk : k ≤ n)
    (P : RandStrategy A Y n) :
    (trajPMF M n P).map (takePrefixTraj k hk) = trajPMF M k (prefixRandStrategy hk P) := by
  induction n with
  | zero => obtain rfl : k = 0 := Nat.le_zero.1 hk; exact PMF.map_id _
  | succ m ih =>
    rcases Nat.of_le_succ hk with hkm | rfl
    · have hcomp : takePrefixTraj k hk = (takePrefixTraj k hkm : Traj X A Y m → _) ∘ initTraj :=
        funext fun ω ↦ takePrefixTraj_step hkm ω
      rw [hcomp, ← PMF.map_comp, trajPMF_map_initTraj, ih hkm, prefixRandStrategy_initRandStrategy]
    · exact PMF.map_id _
private lemma trajPMF_succ_joint_state_action_last
    (M : POMDP X A Y) (m : ℕ) (P : RandStrategy A Y (m + 1))
    (x_th : Fin (m + 1) → X) (a_cur : A) (c : (Fin m → A) × (Fin m → Y)) :
    ((trajPMF M (m + 1) P).map (fun ω : Traj X A Y (m + 1) ↦
        ((ω.1, ω.2.1 (Fin.last m)), (Fin.init ω.2.1, Fin.init ω.2.2)))
      ((x_th, a_cur), c)).toReal = (trajWithNextPMF M m (initRandStrategy P)
        ((Fin.init x_th, c.1, c.2), x_th (Fin.last m))).toReal *
        (P (Fin.last m) c.1 c.2 a_cur).toReal := by
  rcases c with ⟨a_bf, y_bf⟩
  have hmap : (trajPMF M (m + 1) P).map (fun ω : Traj X A Y (m + 1) ↦
        ((ω.1, ω.2.1 (Fin.last m)), (Fin.init ω.2.1, Fin.init ω.2.2))) =
      (trajWithNextPMF M m (initRandStrategy P)).bind fun ⟨ω, x_cur⟩ ↦
        (P (Fin.last m) ω.2.1 ω.2.2).map fun a_cur' ↦
          ((Fin.snoc ω.1 x_cur, a_cur'), (ω.2.1, ω.2.2)) := by
    rw [trajPMF, PMF.map_comp, trajWithNextPMF, PMF.map_bind]; congr 1; funext ⟨ω, x_cur⟩
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, snocTraj,
      Fin.snoc_last, Fin.init_snoc, pmf_map_const, PMF.bind_const]; rfl
  rw [hmap, PMF.bind_apply, tsum_eq_single ((Fin.init x_th, a_bf, y_bf), x_th (Fin.last m))]
  · dsimp only; rw [PMF.map_apply, tsum_eq_single a_cur]
    · rw [Fin.snoc_init_self, ite_eq_left rfl, ENNReal.toReal_mul]
    · intro a' ha'; simp [Ne.symm ha']
  · rintro ⟨⟨x₀, a₀, y₀⟩, x_cur⟩ hne; dsimp only; rw [PMF.map_apply, tsum_eq_zero_iff.2]
    · simp
    · intro a'
      have hne' : ((x_th, a_cur), (a_bf, y_bf)) ≠ ((Fin.snoc x₀ x_cur, a'), (a₀, y₀)) := by
        intro h; simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, _⟩, rfl, rfl⟩; exact hne (by simp)
      simp [hne']
/-- **Controller Markov chain** $X^t \leftrightarrow (A^{t-1}, Y^{t-1}) \leftrightarrow A_t$. -/
theorem isCondIndep_state_action_trajPMF [Finite X] [Finite A]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) :
    IsCondIndep (trajPMF M n P) (fun ω ↦ histThrough t ω.1)
      (fun ω ↦ ω.2.1 t) (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2)) := by
  let π : Traj X A Y n → Traj X A Y (t.1 + 1) := takePrefixTraj (t.1 + 1) t.2
  have hlast : IsCondIndep ((trajPMF M n P).map π) (fun ω : Traj X A Y (t.1 + 1) ↦ ω.1)
      (fun ω : Traj X A Y (t.1 + 1) ↦ ω.2.1 (Fin.last t.1))
      (fun ω : Traj X A Y (t.1 + 1) ↦ (Fin.init ω.2.1, Fin.init ω.2.2)) := by
    rw [trajPMF_map_takePrefixTraj]
    set P' := prefixRandStrategy t.2 P
    exact isCondIndep_of_factor (trajPMF M (t.1 + 1) P')
      (fun ω ↦ ω.1) (fun ω ↦ ω.2.1 (Fin.last t.1)) (fun ω ↦ (Fin.init ω.2.1, Fin.init ω.2.2))
      (fun x_th c ↦ (trajWithNextPMF M t.1 (initRandStrategy P')
        ((Fin.init x_th, c.1, c.2), x_th (Fin.last t.1))).toReal)
      (fun a_cur c ↦ (P' (Fin.last t.1) c.1 c.2 a_cur).toReal)
      (trajPMF_succ_joint_state_action_last M t.1 P')
  exact isCondIndep_comp (trajPMF M n P) π
    (fun ω ↦ ω.1) (fun ω ↦ ω.2.1 (Fin.last t.1)) (fun ω ↦ (Fin.init ω.2.1, Fin.init ω.2.2)) hlast
/-- Expected total cost $\mathbf{E}^P\{c_n(A^n, X^n)\}$ under randomized strategy $P$. -/
def expectedTotalCost [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : ℝ :=
  ∑ ω : Traj X A Y n, (trajPMF M n P ω).toReal * M.totalCost n ω.2.1 ω.1
/-- Definitional unfolding of `expectedTotalCost`. -/
lemma expectedTotalCost_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : expectedTotalCost M n P =
      ∑ ω : Traj X A Y n, (trajPMF M n P ω).toReal * M.totalCost n ω.2.1 ω.1 := rfl
/-- Expected total cost is non-negative. -/
theorem expectedTotalCost_nonneg [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : 0 ≤ expectedTotalCost M n P :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg ENNReal.toReal_nonneg (M.totalCost_nonneg n ω.2.1 ω.1)
/-- Expected time-averaged cost $\frac{1}{n} \mathbf{E}^P\{c_n(A^n, X^n)\}$ under strategy $P$. -/
def expectedAvgCost [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : ℝ := expectedTotalCost M n P / (n : ℝ)
/-- Definitional unfolding of `expectedAvgCost`. -/
lemma expectedAvgCost_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    expectedAvgCost M n P = expectedTotalCost M n P / (n : ℝ) := rfl
/-- Expected time-averaged cost is non-negative. -/
theorem expectedAvgCost_nonneg [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : 0 ≤ expectedAvgCost M n P :=
  div_nonneg (expectedTotalCost_nonneg M n P) (Nat.cast_nonneg n)
/-- Set $\mathcal{P}_n(\kappa)$ of admissible horizon-$n$ randomized control strategies. -/
def admissibleStrategies [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) : Set (RandStrategy A Y n) := {P | expectedAvgCost M n P ≤ κ}
/-- Membership in `admissibleStrategies M n κ`. -/
@[simp, grind =] lemma mem_admissibleStrategies_iff [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) (P : RandStrategy A Y n) :
    P ∈ admissibleStrategies M n κ ↔ expectedAvgCost M n P ≤ κ := Iff.rfl
end POMDPModel
/-! ## Section II-B: Operational Signalling and Control Codes (Definition 2.1) -/
section OperationalCodes
variable {X A Y : Type*}
/-- Deterministic horizon-$n$ feedback control policy. -/
abbrev DetStrategy (A Y : Type*) (n : ℕ) : Type _ := ∀ t : Fin n, (Fin t.1 → A) → (Fin t.1 → Y) → A
/-- Embed a deterministic feedback policy $e$ as a Dirac-valued randomized strategy. -/
def detToRandStrategy {n : ℕ} (e : DetStrategy A Y n) : RandStrategy A Y n :=
  fun t a_bf y_bf ↦ PMF.pure (e t a_bf y_bf)
/-- Definitional unfolding of `detToRandStrategy`. -/
lemma detToRandStrategy_def {n : ℕ} (e : DetStrategy A Y n) :
    detToRandStrategy e = fun t a_bf y_bf ↦ PMF.pure (e t a_bf y_bf) := rfl
@[simp, grind =] lemma detToRandStrategy_apply {n : ℕ} (e : DetStrategy A Y n)
    (t : Fin n) (a_bf : Fin t.1 → A) (y_bf : Fin t.1 → Y) :
    detToRandStrategy e t a_bf y_bf = PMF.pure (e t a_bf y_bf) := rfl
/-- Restrict a horizon-$n$ deterministic policy to its prefix of length $k \le n$. -/
def prefixDetStrategy {k n : ℕ} (hk : k ≤ n) (e : DetStrategy A Y n) : DetStrategy A Y k :=
  fun t a_bf y_bf ↦ e ⟨t.1, t.2.trans_le hk⟩ a_bf y_bf
@[simp] lemma prefixRandStrategy_detToRandStrategy {k n : ℕ} (hk : k ≤ n) (e : DetStrategy A Y n) :
    prefixRandStrategy hk (detToRandStrategy e) = detToRandStrategy (prefixDetStrategy hk e) := rfl
/-- Indicator formula for `strategyWeight` of a deterministic strategy `detToRandStrategy e`. -/
theorem strategyWeight_detToRandStrategy [DecidableEq A] {n : ℕ}
    (e : DetStrategy A Y n) (a : Fin n → A) (y : Fin n → Y) :
    strategyWeight (detToRandStrategy e) a y =
      if ∀ t : Fin n, e t (histBefore t a) (histBefore t y) = a t then 1 else 0 := by
  rw [strategyWeight]
  split_ifs with h
  · exact Finset.prod_eq_one fun t _ ↦ by simp [PMF.pure_apply, h t]
  · push Not at h; rcases h with ⟨t₀, ht₀⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [PMF.pure_apply, Ne.symm ht₀])
/-- Controller-encoder strategy family. -/
abbrev EncoderStrategy (M_card : ℕ) (A Y : Type*) (n : ℕ) : Type _ := Fin M_card → DetStrategy A Y n
/-- Restrict a horizon-$n$ controller-encoder strategy to its prefix of length $k \le n$. -/
def prefixEncoderStrategy {M_card k n : ℕ} (hk : k ≤ n)
    (g : EncoderStrategy M_card A Y n) : EncoderStrategy M_card A Y k :=
  fun m ↦ prefixDetStrategy hk (g m)
/-- Operational signalling and control code $(g^n, d_n)$ of horizon $n$. -/
@[ext]
structure OperationalCode (M_card : ℕ) (A Y : Type*) (n : ℕ) where
  /-- Controller-encoder strategy. -/
  encoder : EncoderStrategy M_card A Y n
  /-- Decoder map $d_n : Y^n \to \mathrm{Fin}\,M_{\mathrm{card}}$. -/
  decoder : (Fin n → Y) → Fin M_card
/-- Joint distribution $\mathbf{P}^g_{M^{(n)}, X^n, A^n, Y^n}$ under uniform message and $g$. -/
def codeJointPMF (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) : PMF (Fin M_card × Traj X A Y n) :=
  (PMF.uniformFintype (Fin M_card)).bind fun m ↦
    (trajPMF M n (detToRandStrategy (g m))).map (Prod.mk m)
/-- Definitional unfolding of `codeJointPMF`. -/
lemma codeJointPMF_def (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) :
    codeJointPMF M n g = (PMF.uniformFintype (Fin M_card)).bind fun m ↦
        (trajPMF M n (detToRandStrategy (g m))).map (Prod.mk m) := rfl
/-- Pointwise evaluation of `codeJointPMF M n g` at `(m, ω)`. -/
@[simp, grind =] theorem codeJointPMF_apply (M : POMDP X A Y) (n : ℕ)
    {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n)
    (m : Fin M_card) (ω : Traj X A Y n) :
    codeJointPMF M n g (m, ω) = (M_card : ℝ≥0∞)⁻¹ * trajPMF M n (detToRandStrategy (g m)) ω := by
  rw [codeJointPMF, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single ω]
    · simp
    · intro ω' hω'; simp [Ne.symm hω']
  · intro m' hm'; rw [PMF.map_apply, tsum_eq_zero_iff.2]
    · simp
    · intro ω'; simp [Ne.symm hm']
/-- The message marginal of `codeJointPMF M n g` is uniform on `Fin M_card`. -/
@[simp] theorem codeJointPMF_map_fst (M : POMDP X A Y) (n : ℕ)
    {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    (codeJointPMF M n g).map Prod.fst = PMF.uniformFintype (Fin M_card) := by
  rw [codeJointPMF, PMF.map_bind]
  have hinner : (fun m : Fin M_card ↦
      ((trajPMF M n (detToRandStrategy (g m))).map (Prod.mk m)).map Prod.fst) = PMF.pure := by
    funext m
    rw [PMF.map_comp, show Prod.fst ∘ Prod.mk m = fun _ : Traj X A Y n ↦ m from rfl, pmf_map_const]
  rw [hinner, PMF.bind_pure]
/-- Prefix marginal theorem for `codeJointPMF` under `takePrefixTraj`. -/
@[simp] theorem codeJointPMF_map_takePrefixTraj (M : POMDP X A Y) {k n : ℕ} (hk : k ≤ n)
    {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    (codeJointPMF M n g).map (Prod.map id (takePrefixTraj k hk)) =
      codeJointPMF M k (prefixEncoderStrategy hk g) := by
  rw [codeJointPMF, codeJointPMF, PMF.map_bind]; congr 1; funext m
  rw [PMF.map_comp, show Prod.map id (takePrefixTraj k hk) ∘ Prod.mk m =
      Prod.mk m ∘ takePrefixTraj k hk from rfl,
    ← PMF.map_comp, trajPMF_map_takePrefixTraj, prefixRandStrategy_detToRandStrategy]; rfl
private lemma codeJointPMF_succ_joint_msg_obs_last
    (M : POMDP X A Y) (m : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y (m + 1))
    (msg : Fin M_card) (y_cur : Y) (c : (Fin (m + 1) → A) × (Fin m → Y)) :
    ((codeJointPMF M (m + 1) g).map (fun ω : Fin M_card × Traj X A Y (m + 1) ↦
        ((ω.1, ω.2.2.2 (Fin.last m)), (ω.2.2.1, Fin.init ω.2.2.2)))
      ((msg, y_cur), c)).toReal = ((M_card : ℝ≥0∞)⁻¹ *
        ∏ s : Fin (m + 1), detToRandStrategy (g msg) s (histBefore s c.1)
            (takePrefix s.1 (Nat.lt_succ_iff.mp s.2) c.2) (c.1 s)).toReal *
        (∑' x_th : Fin (m + 1) → X,
          envLikelihood M (m + 1) x_th c.1 (Fin.snoc c.2 y_cur)).toReal := by
  rcases c with ⟨a_th, y_bf⟩
  have hmap : (codeJointPMF M (m + 1) g).map (fun ω : Fin M_card × Traj X A Y (m + 1) ↦
        ((ω.1, ω.2.2.2 (Fin.last m)), (ω.2.2.1, Fin.init ω.2.2.2))) =
      (PMF.uniformFintype (Fin M_card)).bind fun msg' ↦
        (trajPMF M (m + 1) (detToRandStrategy (g msg'))).map fun ω ↦
          ((msg', ω.2.2 (Fin.last m)), (ω.2.1, Fin.init ω.2.2)) := by
    rw [codeJointPMF, PMF.map_bind]; congr 1; funext msg'; rw [PMF.map_comp]; rfl
  have htraj : ((trajPMF M (m + 1) (detToRandStrategy (g msg))).map fun ω : Traj X A Y (m + 1) ↦
      ((msg, ω.2.2 (Fin.last m)), (ω.2.1, Fin.init ω.2.2))) ((msg, y_cur), (a_th, y_bf)) =
      (trajPMF M (m + 1) (detToRandStrategy (g msg))).map Prod.snd (a_th, Fin.snoc y_bf y_cur) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ⟨x_th, a_th', y_th⟩ ↦ ?_
    have heq : (((msg, y_cur), (a_th, y_bf)) = ((msg, y_th (Fin.last m)), (a_th', Fin.init y_th))) ↔
        (a_th, Fin.snoc y_bf y_cur) = (a_th', y_th) := by
      constructor
      · intro h
        simp only [Prod.mk.injEq] at h; rcases h with ⟨⟨_, rfl⟩, rfl, rfl⟩; rw [Fin.snoc_init_self]
      · intro h; simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, h2⟩; rw [← h2]; simp
    by_cases h : (a_th, Fin.snoc y_bf y_cur) = (a_th', y_th)
    · rw [ite_eq_left (heq.2 h), ite_eq_left h]
    · rw [ite_eq_right (mt heq.1 h), ite_eq_right h]
  have hsnd : (trajPMF M (m + 1) (detToRandStrategy (g msg))).map Prod.snd
      (a_th, Fin.snoc y_bf y_cur) = (∏ s : Fin (m + 1),
        detToRandStrategy (g msg) s (histBefore s a_th)
          (takePrefix s.1 (Nat.lt_succ_iff.mp s.2) y_bf) (a_th s)) *
        ∑' x_th : Fin (m + 1) → X, envLikelihood M (m + 1) x_th a_th (Fin.snoc y_bf y_cur) := by
    rw [PMF.map_snd_apply]
    have hsw : strategyWeight (detToRandStrategy (g msg)) a_th (Fin.snoc y_bf y_cur) =
        ∏ s : Fin (m + 1), detToRandStrategy (g msg) s (histBefore s a_th)
            (takePrefix s.1 (Nat.lt_succ_iff.mp s.2) y_bf) (a_th s) := by
      rw [strategyWeight]; exact Finset.prod_congr rfl fun s _ ↦ by rw [histBefore_snoc]
    simp_rw [trajPMF_apply, hsw, ENNReal.tsum_mul_left]
  rw [hmap, PMF.bind_apply, tsum_eq_single msg]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, htraj, hsnd, ← mul_assoc, ENNReal.toReal_mul]
  · intro msg' hne; rw [PMF.map_apply, tsum_eq_zero_iff.2]
    · simp
    · intro ω; simp [Ne.symm hne]
/-- **Channel Markov chain** $M^{(n)} \leftrightarrow (A^t, Y^{t-1}) \leftrightarrow Y_t$. -/
theorem isCondIndep_msg_obs_codeJointPMF [Finite Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) : IsCondIndep (codeJointPMF M n g) Prod.fst
      (fun ω ↦ ω.2.2.2 t) (fun ω ↦ (histThrough t ω.2.2.1, histBefore t ω.2.2.2)) := by
  let π : Fin M_card × Traj X A Y n → Fin M_card × Traj X A Y (t.1 + 1) :=
    Prod.map id (takePrefixTraj (t.1 + 1) t.2)
  have hlast : IsCondIndep ((codeJointPMF M n g).map π)
      (fun ω : Fin M_card × Traj X A Y (t.1 + 1) ↦ ω.1)
      (fun ω : Fin M_card × Traj X A Y (t.1 + 1) ↦ ω.2.2.2 (Fin.last t.1))
      (fun ω : Fin M_card × Traj X A Y (t.1 + 1) ↦ (ω.2.2.1, Fin.init ω.2.2.2)) := by
    rw [codeJointPMF_map_takePrefixTraj]
    set g' := prefixEncoderStrategy t.2 g
    exact isCondIndep_of_factor (codeJointPMF M (t.1 + 1) g')
      (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2 (Fin.last t.1)) (fun ω ↦ (ω.2.2.1, Fin.init ω.2.2.2))
      (fun msg c ↦ ((M_card : ℝ≥0∞)⁻¹ * ∏ s : Fin (t.1 + 1),
          detToRandStrategy (g' msg) s (histBefore s c.1)
            (takePrefix s.1 (Nat.lt_succ_iff.mp s.2) c.2) (c.1 s)).toReal)
      (fun y_cur c ↦ (∑' x_th : Fin (t.1 + 1) → X,
        envLikelihood M (t.1 + 1) x_th c.1 (Fin.snoc c.2 y_cur)).toReal)
      (codeJointPMF_succ_joint_msg_obs_last M t.1 g')
  exact isCondIndep_comp (codeJointPMF M n g) π
    (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2 (Fin.last t.1)) (fun ω ↦ (ω.2.2.1, Fin.init ω.2.2.2)) hlast
/-- Finset of messages consistent with action-observation prefix $(a^{k-1}, y^{k-1})$ under $g$. -/
def consistentMsgs {M_card : ℕ} {n : ℕ} (g : EncoderStrategy M_card A Y n) (k : ℕ) (hk : k ≤ n)
    (a_bf : Fin k → A) (y_bf : Fin k → Y) : Finset (Fin M_card) :=
  let _ : DecidableEq A := Classical.decEq A
  Finset.univ.filter fun m ↦ ∀ s : Fin k,
    g m ⟨s.1, s.2.trans_le hk⟩ (histBefore s a_bf) (histBefore s y_bf) = a_bf s
@[simp] lemma mem_consistentMsgs_iff {M_card : ℕ} {n : ℕ}
    (g : EncoderStrategy M_card A Y n) (k : ℕ) (hk : k ≤ n)
    (a_bf : Fin k → A) (y_bf : Fin k → Y) (m : Fin M_card) :
    m ∈ consistentMsgs g k hk a_bf y_bf ↔ ∀ s : Fin k,
      g m ⟨s.1, s.2.trans_le hk⟩ (histBefore s a_bf) (histBefore s y_bf) = a_bf s := by
  simp [consistentMsgs]
@[simp] lemma consistentMsgs_zero {M_card : ℕ} {n : ℕ}
    (g : EncoderStrategy M_card A Y n) (hk : 0 ≤ n) (a_bf : Fin 0 → A) (y_bf : Fin 0 → Y) :
    consistentMsgs g 0 hk a_bf y_bf = Finset.univ := by ext m; simp
lemma consistentMsgs_succ_takePrefix [DecidableEq A] {M_card : ℕ} {n : ℕ}
    (g : EncoderStrategy M_card A Y n) {k : ℕ} (hk : k + 1 ≤ n) (a : Fin n → A) (y : Fin n → Y) :
    consistentMsgs g (k + 1) hk (takePrefix (k + 1) hk a) (takePrefix (k + 1) hk y) =
      (consistentMsgs g k (Nat.le_of_succ_le hk) (takePrefix k (Nat.le_of_succ_le hk) a)
        (takePrefix k (Nat.le_of_succ_le hk) y)).filter
        fun m ↦ g m ⟨k, hk⟩ (takePrefix k (Nat.le_of_succ_le hk) a)
          (takePrefix k (Nat.le_of_succ_le hk) y) = a ⟨k, hk⟩ := by
  ext m
  simp only [Finset.mem_filter, mem_consistentMsgs_iff, histBefore_takePrefix, takePrefix_apply]
  refine ⟨fun h ↦ ⟨fun s ↦ h s.castSucc, h (Fin.last k)⟩, fun ⟨h1, h2⟩ s ↦ ?_⟩
  exact Fin.lastCases h2 (fun j ↦ h1 j) s
/-- Randomized control strategy $P^g \in \mathcal{P}_n$ induced by encoder $g$. -/
def codeInducedStrategy {M_card : ℕ} [NeZero M_card] {n : ℕ}
    (g : EncoderStrategy M_card A Y n) : RandStrategy A Y n := fun t a_bf y_bf ↦
    let S := consistentMsgs g t.1 t.2.le a_bf y_bf
    if hS : S.Nonempty then
      have _ : Nonempty {m : Fin M_card // m ∈ S} := hS.to_subtype
      (PMF.uniformFintype {m : Fin M_card // m ∈ S}).map fun m ↦ g m.1 t a_bf y_bf else
      PMF.pure (g 0 t a_bf y_bf)
private lemma card_consistentMsgs_mul_codeInducedStrategy {M_card : ℕ} [NeZero M_card] {n : ℕ}
    (g : EncoderStrategy M_card A Y n) (t : Fin n) (a : Fin n → A) (y : Fin n → Y) :
    ((consistentMsgs g t.1 t.2.le (takePrefix t.1 t.2.le a) (takePrefix t.1 t.2.le y)).card :
        ℝ≥0∞) * codeInducedStrategy g t (histBefore t a) (histBefore t y) (a t) =
      ((consistentMsgs g (t.1 + 1) t.2 (takePrefix (t.1 + 1) t.2 a)
        (takePrefix (t.1 + 1) t.2 y)).card : ℝ≥0∞) := by
  classical
  rw [consistentMsgs_succ_takePrefix g t.2 a y]
  dsimp only [codeInducedStrategy, histBefore_eq_takePrefix]
  set S := consistentMsgs g t.1 t.2.le (takePrefix t.1 t.2.le a) (takePrefix t.1 t.2.le y)
  split_ifs with hS
  · have _ : Nonempty {m : Fin M_card // m ∈ S} := hS.to_subtype; rw [PMF.map_apply, tsum_fintype]
    simp_rw [PMF.uniformFintype_apply, Fintype.card_coe]
    have hsum : (∑ x : {m : Fin M_card // m ∈ S},
        if a t = g x.1 t (takePrefix t.1 t.2.le a) (takePrefix t.1 t.2.le y) then
          (S.card : ℝ≥0∞)⁻¹ else 0) =
        ∑ m ∈ S, if g m t (takePrefix t.1 t.2.le a) (takePrefix t.1 t.2.le y) = a t then
            (S.card : ℝ≥0∞)⁻¹ else 0 := by
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : g x.1 t (takePrefix t.1 t.2.le a) (takePrefix t.1 t.2.le y) = a t
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_left_comm (S.card : ℝ≥0∞), ENNReal.mul_inv_cancel
        (Nat.cast_ne_zero.2 hS.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; simp [hS]
private lemma card_mul_prod_codeInducedStrategy {M_card : ℕ} [NeZero M_card] {n : ℕ}
    (g : EncoderStrategy M_card A Y n) (a : Fin n → A) (y : Fin n → Y) (k : ℕ) (hk : k ≤ n) :
    (M_card : ℝ≥0∞) * (∏ s : Fin k,
        codeInducedStrategy g ⟨s.1, s.2.trans_le hk⟩ (histBefore ⟨s.1, s.2.trans_le hk⟩ a)
          (histBefore ⟨s.1, s.2.trans_le hk⟩ y) (a ⟨s.1, s.2.trans_le hk⟩)) =
      ((consistentMsgs g k hk (takePrefix k hk a) (takePrefix k hk y)).card : ℝ≥0∞) := by
  induction k with
  | zero => simp [consistentMsgs_zero]
  | succ m ih =>
    have hm : m ≤ n := Nat.le_of_succ_le hk
    rw [Fin.prod_univ_castSucc, ← mul_assoc]; exact (congrArg (· * _) (ih hm)).trans
      (card_consistentMsgs_mul_codeInducedStrategy g ⟨m, hk⟩ a y)
/-- Strategy weight of `codeInducedStrategy g` as the uniform message average over $g(m)$. -/
theorem strategyWeight_codeInducedStrategy {M_card : ℕ} [NeZero M_card] {n : ℕ}
    (g : EncoderStrategy M_card A Y n) (a : Fin n → A) (y : Fin n → Y) :
    strategyWeight (codeInducedStrategy g) a y = ∑ m : Fin M_card,
        (M_card : ℝ≥0∞)⁻¹ * strategyWeight (detToRandStrategy (g m)) a y := by
  classical
  have h1 := card_mul_prod_codeInducedStrategy g a y n le_rfl
  change (M_card : ℝ≥0∞) * strategyWeight (codeInducedStrategy g) a y =
    ((consistentMsgs g n le_rfl a y).card : ℝ≥0∞) at h1
  have h2 : ((consistentMsgs g n le_rfl a y).card : ℝ≥0∞) =
      ∑ m : Fin M_card, strategyWeight (detToRandStrategy (g m)) a y := by
    simp_rw [strategyWeight_detToRandStrategy]
    rw [← Finset.sum_filter, show (Finset.univ.filter fun m : Fin M_card ↦
        ∀ t : Fin n, g m t (histBefore t a) (histBefore t y) = a t) =
      consistentMsgs g n le_rfl a y by ext m; simp, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2] at h1; rw [← Finset.mul_sum, ← h1, ← mul_assoc,
    ENNReal.inv_mul_cancel (Nat.cast_ne_zero.2 (NeZero.ne M_card)) (ENNReal.natCast_ne_top _),
    one_mul]
/-- **Marginal trajectory distribution theorem** for `codeJointPMF M n g`. -/
@[simp] theorem codeJointPMF_map_snd (M : POMDP X A Y) (n : ℕ)
    {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    (codeJointPMF M n g).map Prod.snd = trajPMF M n (codeInducedStrategy g) := by
  ext ω; rw [PMF.map_snd_apply, tsum_fintype, trajPMF_apply, strategyWeight_codeInducedStrategy,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [codeJointPMF_apply, trajPMF_apply, mul_assoc]
/-- **Controller Markov chain for operational codes** under `codeJointPMF`. -/
theorem isCondIndep_state_action_codeJointPMF [Finite X] [Finite A]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) (t : Fin n) :
    IsCondIndep (codeJointPMF M n g) (fun ω ↦ histThrough t ω.2.1)
      (fun ω ↦ ω.2.2.1 t) (fun ω ↦ (histBefore t ω.2.2.1, histBefore t ω.2.2.2)) := by
  have h := isCondIndep_state_action_trajPMF M n (codeInducedStrategy g) t
  rw [← codeJointPMF_map_snd M n g] at h; exact isCondIndep_comp (codeJointPMF M n g) Prod.snd
    (fun ω ↦ histThrough t ω.1) (fun ω ↦ ω.2.1 t) (fun ω ↦ (histBefore t ω.2.1, histBefore t ω.2.2))
    h
/-- Expected total cost $\mathbf{E}^g\{c_n(A^n, X^n)\}$ under controller-encoder strategy $g$. -/
def codeExpectedTotalCost [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) : ℝ := ∑ ω : Fin M_card × Traj X A Y n,
    (codeJointPMF M n g ω).toReal * M.totalCost n ω.2.2.1 ω.2.1
/-- Definitional unfolding of `codeExpectedTotalCost`. -/
lemma codeExpectedTotalCost_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeExpectedTotalCost M n g = ∑ ω : Fin M_card × Traj X A Y n,
        (codeJointPMF M n g ω).toReal * M.totalCost n ω.2.2.1 ω.2.1 := rfl
/-- Expected total cost under encoder $g$ equals that of `codeInducedStrategy g`. -/
theorem codeExpectedTotalCost_eq_expectedTotalCost [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeExpectedTotalCost M n g = expectedTotalCost M n (codeInducedStrategy g) := by
  rw [codeExpectedTotalCost, Fintype.sum_prod_type_right, expectedTotalCost]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  dsimp only
  rw [← Finset.sum_mul, ← pmf_map_snd_toReal (codeJointPMF M n g) ω, codeJointPMF_map_snd]
/-- Expected total cost under encoder $g$ as the uniform average over messages. -/
theorem codeExpectedTotalCost_eq_avg_messages [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeExpectedTotalCost M n g =
      (M_card : ℝ)⁻¹ * ∑ m : Fin M_card, expectedTotalCost M n (detToRandStrategy (g m)) := by
  rw [codeExpectedTotalCost, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [expectedTotalCost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [codeJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_assoc]
/-- Expected time-averaged cost $\frac{1}{n} \mathbf{E}^g\{c_n(A^n, X^n)\}$ under encoder $g$. -/
def codeExpectedAvgCost [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) : ℝ := codeExpectedTotalCost M n g / (n : ℝ)
/-- Definitional unfolding of `codeExpectedAvgCost`. -/
lemma codeExpectedAvgCost_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeExpectedAvgCost M n g = codeExpectedTotalCost M n g / (n : ℝ) := rfl
/-- Expected time-averaged cost under encoder $g$ equals that of `codeInducedStrategy g`. -/
theorem codeExpectedAvgCost_eq_expectedAvgCost [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) :
    codeExpectedAvgCost M n g = expectedAvgCost M n (codeInducedStrategy g) := by
  rw [codeExpectedAvgCost, expectedAvgCost, codeExpectedTotalCost_eq_expectedTotalCost]
/-- Set $\mathcal{E}_n(\kappa)$ of admissible horizon-$n$ controller-encoder strategies. -/
def admissibleEncoders [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n M_card : ℕ) [NeZero M_card] (κ : ℝ) :
    Set (EncoderStrategy M_card A Y n) := {g | codeExpectedAvgCost M n g ≤ κ}
/-- Membership in `admissibleEncoders M n M_card κ`. -/
@[simp, grind =] lemma mem_admissibleEncoders_iff [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n M_card : ℕ) [NeZero M_card] (κ : ℝ) (g : EncoderStrategy M_card A Y n) :
    g ∈ admissibleEncoders M n M_card κ ↔ codeExpectedAvgCost M n g ≤ κ := Iff.rfl
/-- An encoder $g$ lies in $\mathcal{E}_n(\kappa)$ iff `codeInducedStrategy g` is admissible. -/
theorem codeInducedStrategy_mem_admissibleStrategies_iff [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n M_card : ℕ) [NeZero M_card] (κ : ℝ) (g : EncoderStrategy M_card A Y n) :
    codeInducedStrategy g ∈ admissibleStrategies M n κ ↔ g ∈ admissibleEncoders M n M_card κ := by
  rw [mem_admissibleStrategies_iff, mem_admissibleEncoders_iff,
    codeExpectedAvgCost_eq_expectedAvgCost]
/-- Embedding $\mathcal{E}_n(\kappa) \to \mathcal{P}_n(\kappa)$ via `codeInducedStrategy`. -/
theorem codeInducedStrategy_mem_admissibleStrategies [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n M_card : ℕ} [NeZero M_card] {κ : ℝ}
    {g : EncoderStrategy M_card A Y n} (hg : g ∈ admissibleEncoders M n M_card κ) :
    codeInducedStrategy g ∈ admissibleStrategies M n κ :=
  (codeInducedStrategy_mem_admissibleStrategies_iff M n M_card κ g).2 hg
/-- Conditional decoding error probability $\mathbb{P}\{d_n(Y^n) \neq m \mid M^{(n)} = m\}$. -/
def codeCondErrorProb [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ}
    (C : OperationalCode M_card A Y n) (m : Fin M_card) : ℝ := ∑ ω : Traj X A Y n,
    if C.decoder ω.2.2 ≠ m then (trajPMF M n (detToRandStrategy (C.encoder m)) ω).toReal else 0
lemma codeCondErrorProb_def [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ)
    {M_card : ℕ} (C : OperationalCode M_card A Y n) (m : Fin M_card) :
    codeCondErrorProb M n C m = ∑ ω : Traj X A Y n,
      if C.decoder ω.2.2 ≠ m then
        (trajPMF M n (detToRandStrategy (C.encoder m)) ω).toReal else 0 := rfl
/-- Average decoding error probability. -/
def codeErrorProb [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (C : OperationalCode M_card A Y n) : ℝ := ∑ ω : Fin M_card × Traj X A Y n,
    if C.decoder ω.2.2.2 ≠ ω.1 then (codeJointPMF M n C.encoder ω).toReal else 0
/-- Definitional unfolding of `codeErrorProb`. -/
lemma codeErrorProb_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    codeErrorProb M n C = ∑ ω : Fin M_card × Traj X A Y n,
        if C.decoder ω.2.2.2 ≠ ω.1 then (codeJointPMF M n C.encoder ω).toReal else 0 := rfl
/-- Equivalence of `codeErrorProb` with the uniform message average of `codeCondErrorProb`. -/
theorem codeErrorProb_eq_avg_condErrorProb [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card] (C : OperationalCode M_card A Y n) :
    codeErrorProb M n C = (M_card : ℝ)⁻¹ * ∑ m : Fin M_card, codeCondErrorProb M n C m := by
  rw [codeErrorProb, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [codeCondErrorProb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs with h
  · rw [codeJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · simp
/-- Decoding error probability is non-negative. -/
theorem codeErrorProb_nonneg [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (C : OperationalCode M_card A Y n) : 0 ≤ codeErrorProb M n C :=
  Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
/-- Decoding error probability is at most $1$. -/
theorem codeErrorProb_le_one [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (C : OperationalCode M_card A Y n) : codeErrorProb M n C ≤ 1 := by
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans_eq (codeJointPMF M n C.encoder).sum_toReal_eq_one
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
/-- Signalling rate $r_n = \frac{1}{n} \log |\mathcal{M}^{(n)}|$ of a horizon-$n$ code. -/
def signallingRate (n M_card : ℕ) : ℝ := Real.log (M_card : ℝ) / (n : ℝ)
/-- Definitional unfolding of `signallingRate`. -/
lemma signallingRate_def (n M_card : ℕ) :
    signallingRate n M_card = Real.log (M_card : ℝ) / (n : ℝ) := rfl
/-- Signalling rate is non-negative for every $n, M_{\mathrm{card}} \in \mathbb{N}$. -/
theorem signallingRate_nonneg (n M_card : ℕ) : 0 ≤ signallingRate n M_card := by
  rw [signallingRate]; rcases eq_or_ne M_card 0 with rfl | hM
  · simp
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hM))
      (Nat.cast_nonneg n)
/-- Achievability of a control-coding rate $R$ under average cost constraint $\kappa$. -/
def IsAchievableCCRate [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (κ R : ℝ) : Prop :=
  ∃ (M_card : ℕ → ℕ) (_ : ∀ n, NeZero (M_card n)) (C : ∀ n, OperationalCode (M_card n) A Y n),
    (∀ n, (C n).encoder ∈ admissibleEncoders M n (M_card n) κ) ∧
      Filter.Tendsto (fun n ↦ codeErrorProb M n (C n)) Filter.atTop (nhds 0) ∧
      R ≤ Filter.liminf (fun n ↦ signallingRate n (M_card n)) Filter.atTop
/-- Operational control-coding (CC) capacity. -/
def operationalCCCapacity [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (κ : ℝ) : ℝ :=
  sSup {R : ℝ | IsAchievableCCRate M κ R}
/-- Definitional unfolding of `operationalCCCapacity`. -/
lemma operationalCCCapacity_def [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (κ : ℝ) :
    operationalCCCapacity M κ = sSup {R : ℝ | IsAchievableCCRate M κ R} := rfl
end OperationalCodes
/-! ## Section II-C: Directed Information and Information-Theoretic Control-Coding Capacity -/
section DirectedInformationAndCapacity
variable {X A Y : Type*}
/-- Mutual information $I^g(M^{(n)}; Y^n)$ between message $M^{(n)}$ and observations $Y^n$. -/
def codeMutualInfo [Fintype Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) : ℝ :=
  rvMutualInfo (codeJointPMF M n g) Prod.fst (fun ω ↦ ω.2.2.2)
/-- Definitional unfolding of `codeMutualInfo`. -/
lemma codeMutualInfo_def [Fintype Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) :
    codeMutualInfo M n g = rvMutualInfo (codeJointPMF M n g) Prod.fst (fun ω ↦ ω.2.2.2) := rfl
/-- `codeMutualInfo` is non-negative. -/
theorem codeMutualInfo_nonneg [Fintype Y] (M : POMDP X A Y) (n : ℕ) {M_card : ℕ} [NeZero M_card]
    (g : EncoderStrategy M_card A Y n) : 0 ≤ codeMutualInfo M n g := rvMutualInfo_nonneg _ _ _
/-- Step-$t$ directed information term $I^P(A^t; Y_t \mid Y^{t-1})$ under strategy $P$. -/
def directedInfoStep [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) : ℝ :=
  rvCondMutualInfo (trajPMF M n P)
    (fun ω ↦ histThrough t ω.2.1) (fun ω ↦ ω.2.2 t) (fun ω ↦ histBefore t ω.2.2)
/-- Definitional unfolding of `directedInfoStep`. -/
lemma directedInfoStep_def [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) :
    directedInfoStep M n P t = rvCondMutualInfo (trajPMF M n P)
        (fun ω ↦ histThrough t ω.2.1) (fun ω ↦ ω.2.2 t) (fun ω ↦ histBefore t ω.2.2) := rfl
/-- Each step-$t$ directed information term $I^P(A^t; Y_t \mid Y^{t-1})$ is non-negative. -/
theorem directedInfoStep_nonneg [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) (t : Fin n) :
    0 ≤ directedInfoStep M n P t := rvCondMutualInfo_nonneg _ _ _ _
/-- Directed information $I^P(A^n \to Y^n) \triangleq \sum_{t=1}^n I^P(A^t; Y_t \mid Y^{t-1})$. -/
def directedInfo [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : ℝ :=
  ∑ t : Fin n, directedInfoStep M n P t
/-- Definitional unfolding of `directedInfo`. -/
lemma directedInfo_def [Fintype A] [Fintype Y] (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    directedInfo M n P = ∑ t : Fin n, directedInfoStep M n P t := rfl
/-- Directed information $I^P(A^n \to Y^n)$ is non-negative. -/
theorem directedInfo_nonneg [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) : 0 ≤ directedInfo M n P :=
  Finset.sum_nonneg fun t _ ↦ directedInfoStep_nonneg M n P t
/-- Directed information $I^P(A^n \to Y^n)$ is bounded above by $n \log |Y|$. -/
theorem directedInfo_le_mul_log_card [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (P : RandStrategy A Y n) :
    directedInfo M n P ≤ (n : ℝ) * Real.log (Fintype.card Y) := by
  rw [directedInfo]; refine (Finset.sum_le_sum (g := fun _ ↦ Real.log (Fintype.card Y))
    fun t _ ↦ ?_).trans_eq (by simp)
  rw [directedInfoStep, rvCondMutualInfo_comm, rvCondMutualInfo]
  linarith [rvCondEntropy_nonneg (trajPMF M n P) (fun ω ↦ ω.2.2 t)
      (fun ω ↦ (histThrough t ω.2.1, histBefore t ω.2.2)),
    rvCondEntropy_le_rvEntropy (trajPMF M n P) (fun ω ↦ ω.2.2 t) (fun ω ↦ histBefore t ω.2.2),
    rvEntropy_le_log_card (trajPMF M n P) (fun ω ↦ ω.2.2 t)]
/-- Under `codeJointPMF M n g`, $I^g(A^t; Y_t \mid Y^{t-1})$ equals `directedInfoStep`. -/
theorem rvCondMutualInfo_codeJointPMF_eq_directedInfoStep [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ)
    {M_card : ℕ} [NeZero M_card] (g : EncoderStrategy M_card A Y n) (t : Fin n) :
    rvCondMutualInfo (codeJointPMF M n g)
      (fun ω ↦ histThrough t ω.2.2.1) (fun ω ↦ ω.2.2.2 t) (fun ω ↦ histBefore t ω.2.2.2) =
      directedInfoStep M n (codeInducedStrategy g) t := by
  rw [directedInfoStep, ← codeJointPMF_map_snd M n g]
  simp only [rvCondMutualInfo, rvCondEntropy, rvEntropy, PMF.map_comp]; rfl
/-- Finite-horizon information-theoretic control-coding capacity. -/
def infoCCCapacityFinite [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) : ℝ :=
  sSup (directedInfo M n '' admissibleStrategies M n κ)
/-- Definitional unfolding of `infoCCCapacityFinite`. -/
lemma infoCCCapacityFinite_def [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) :
    infoCCCapacityFinite M n κ = sSup (directedInfo M n '' admissibleStrategies M n κ) := rfl
/-- The image of $\mathcal{P}_n(\kappa)$ under `directedInfo M n` is bounded above. -/
theorem bddAbove_directedInfo_admissibleStrategies [Fintype X] [Fintype A] [Fintype Y]
    (M : POMDP X A Y) (n : ℕ) (κ : ℝ) :
    BddAbove (directedInfo M n '' admissibleStrategies M n κ) := by
  refine ⟨(n : ℝ) * Real.log (Fintype.card Y), ?_⟩
  rintro _ ⟨P, -, rfl⟩
  exact directedInfo_le_mul_log_card M n P
/-- Directed information of any $P \in \mathcal{P}_n(\kappa)$ is at most `infoCCCapacityFinite`. -/
theorem directedInfo_le_infoCCCapacityFinite [Fintype X] [Fintype A] [Fintype Y]
    {M : POMDP X A Y} {n : ℕ} {κ : ℝ}
    {P : RandStrategy A Y n} (hP : P ∈ admissibleStrategies M n κ) :
    directedInfo M n P ≤ infoCCCapacityFinite M n κ :=
  le_csSup (bddAbove_directedInfo_admissibleStrategies M n κ) (Set.mem_image_of_mem _ hP)
/-- Asymptotic information-theoretic control-coding capacity. -/
def infoCCCapacity [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (κ : ℝ) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ infoCCCapacityFinite M n κ / (n : ℝ)) Filter.atTop
/-- Definitional unfolding of `infoCCCapacity`. -/
lemma infoCCCapacity_def [Fintype X] [Fintype A] [Fintype Y] (M : POMDP X A Y) (κ : ℝ) :
    infoCCCapacity M κ =
      Filter.liminf (fun n : ℕ ↦ infoCCCapacityFinite M n κ / (n : ℝ)) Filter.atTop := rfl
end DirectedInformationAndCapacity
end Papers.arxiv_2606_17743
end
