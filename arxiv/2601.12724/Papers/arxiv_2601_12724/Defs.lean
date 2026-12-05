module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishabh Iyer, "Explicit Entropic
   Constructions for Coverage, Facility Location, and Graph Cuts", arXiv:2601.12724 (v1),
   https://arxiv.org/abs/2601.12724. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.PolymatroidCone.AlmostEntropic
public import PaperLib.InformationTheory.Entropy.PolymatroidCone.Basic
public import PaperLib.InformationTheory.Entropy.PolymatroidCone.ZhangYeung
public import PaperLib.InformationTheory.MutualInformation.SubmodularInformation.Basic
public import PaperLib.Optimization.Combinatorial.Submodular
public import PaperLib.Optimization.Combinatorial.SubmodularObjectives

/-!
# Submodular Information Measures, Entropic Set Functions, and Independent-Component Realizations

Foundational definitions and structural theorems for `arXiv:2601.12724v1` (Sections I–III), stated
on the canonical `PaperLib` carriers `InformationTheory.IsEntropicRank`,
`InformationTheory.IsAlmostEntropic`, `InformationTheory.IsPolymatroidRank`,
`InformationTheory.condRank`, `InformationTheory.submodMutualInfo`, and
`InformationTheory.submodCondMutualInfo`:

* **Submodularity and diminishing returns (Section I.A)**: equivalence between the diminishing
  returns property and lattice submodularity.
* **Submodular and combinatorial information measures (Section I.B)**: submodular mutual
  information $I_f(A; B)$, conditional gain $H_f(A \mid B)$
  (`InformationTheory.condRank`, ), and submodular conditional mutual
  information $I_f(A; B \mid C)$ (`InformationTheory.submodCondMutualInfo`,
  ), together with chain rules and nonnegativity on polymatroid rank
  functions.
* **Entropic set functions and SIM-to-Shannon bridges (Sections I.C, II, III)**: Definition 1 via
  canonical `InformationTheory.IsEntropicRank` (including equivalence with heterogeneous
  finite-alphabet random variables `isEntropicRank_iff_exists_hetero_rv`), scaled entropic set
  functions `IsScaledEntropicRank`, embedding into the almost-entropic cone and polymatroid cone
  ($\Gamma_n^\ast \subseteq \overline{\Gamma_n^\ast} \subseteq \Gamma_n$, strict for $n \ge 4$),
  and exact reduction of $I_f(A; B)$, $H_f(A \mid B)$, and $I_f(A; B \mid C)$ to classical Shannon
  mutual information, conditional entropy, and conditional mutual information whenever
  $f(A) = H(X_A)$.
* **Independent-component realization engine and positive modular functions (Sections II.A, III)**:
  closure of `IsEntropicRank` under finite sums, entropic realization of nonnegative biUnion sums
  $A \mapsto \sum_{t \in \bigcup_{i \in A} S_i} w_t$ via `isEntropicRank_modular` and
  `IsEntropicRank.pullbackProfile`, and entropic realization of positive modular set functions.

## Main declarations

* `Papers.arxiv_2601_12724.isSubmodular_iff_diminishing_returns`: equivalence between
   and .
* `Papers.arxiv_2601_12724.submodularMutualInfo`: literal submodular mutual information
  $I_f(A; B) := f(A) + f(B) - f(A \cup B)$, bridged to
  `InformationTheory.submodMutualInfo` when $f(\emptyset) = 0$.
* `Papers.arxiv_2601_12724.IsScaledEntropicRank`: entropic up to a positive constant factor
  (`∃ c > 0, IsEntropicRank (fun A ↦ c * f A)`).
* `Papers.arxiv_2601_12724.isEntropicRank_iff_exists_hetero_rv`: equivalence of canonical
  `InformationTheory.IsEntropicRank` with Definition 1 using arbitrary heterogeneous finite
  alphabets `X : I → Type`.
* `Papers.arxiv_2601_12724.submodularMutualInfo_subsetEntropyRVReal_eq_mutualInfoRV`,
  `Papers.arxiv_2601_12724.condRank_subsetEntropyRVReal_eq_condEntropyRVReal`,
  `Papers.arxiv_2601_12724.submodCondMutualInfo_subsetEntropyRVReal_eq_condMutualInfoRVReal`,
  `Papers.arxiv_2601_12724.IsEntropicRank.exists_rv_sim_eq_shannon`: exact reduction of SIM
  primitives to classical Shannon information measures for entropic functions.
* `Papers.arxiv_2601_12724.isEntropicRank_sum`,
  `Papers.arxiv_2601_12724.isEntropicRank_biUnion_sum`,
  `Papers.arxiv_2601_12724.modularSetFn`,
  `Papers.arxiv_2601_12724.isEntropicRank_modularSetFn`: finite-sum closure, independent
  component engine, and positive modular entropic realization.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2601.12724v1`):
* Section I.A:
  `isSubmodular_iff_diminishing_returns`.
* Section I.B:
  `submodularMutualInfo`, `InformationTheory.condRank`, `InformationTheory.submodCondMutualInfo`,
  and their algebraic and polymatroid properties.
* Section II: `InformationTheory.IsEntropicRank`,
  `InformationTheory.IsAlmostEntropic`, `exists_polymatroid_not_entropic`, `modularSetFn`,
  `isEntropicRank_modularSetFn`.
* Section III (, Definition 1):
  `isEntropicRank_iff_exists_hetero_rv`, `IsScaledEntropicRank`, SIM-to-Shannon equivalence
  theorems, and `isEntropicRank_biUnion_sum`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory

namespace Papers.arxiv_2601_12724

/-! ### Section I.A: Submodularity and diminishing returns -/

section SubmodularityBackground

variable {V : Type*} [DecidableEq V]

/-- Equivalence between the lattice submodularity inequality
$f(A \cup B) + f(A \cap B) \le f(A) + f(B)$ and the diminishing
returns inequality $f(B \cup \{i\}) - f(B) \le f(A \cup \{i\}) - f(A)$ for all $A \subseteq B$
and $i \notin B$. -/
theorem isSubmodular_iff_diminishing_returns {f : Finset V → ℝ} :
    (∀ A B : Finset V, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) ↔
      ∀ ⦃A B : Finset V⦄, A ⊆ B → ∀ ⦃i : V⦄, i ∉ B →
        f (insert i B) - f B ≤ f (insert i A) - f A := by
  simpa [TauCeti.isSubmodular_def, marginalReturn_def] using
    (isSubmodular_iff_marginalReturn_antitone (f := f))

end SubmodularityBackground

/-! ### Section I.B: Submodular and combinatorial information measures (SIMs) -/

section SubmodularInformationMeasures

variable {V : Type*} [DecidableEq V]

/-- **Submodular mutual information** $I_f(A; B) := f(A) + f(B) - f(A \cup B)$. When
$f(\emptyset) = 0$, this coincides with canonical
`InformationTheory.submodMutualInfo f A B`. -/
def submodularMutualInfo (f : Finset V → ℝ) (A B : Finset V) : ℝ :=
  f A + f B - f (A ∪ B)

/-- Definitional unfolding of `submodularMutualInfo`. -/
lemma submodularMutualInfo_def (f : Finset V → ℝ) (A B : Finset V) :
    submodularMutualInfo f A B = f A + f B - f (A ∪ B) := by rfl

/-- When $f(\emptyset) = 0$, literal `submodularMutualInfo` coincides with canonical
`InformationTheory.submodMutualInfo`. -/
theorem submodularMutualInfo_eq_submodMutualInfo {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (A B : Finset V) :
    submodularMutualInfo f A B = submodMutualInfo f A B := by
  rw [submodularMutualInfo_def, submodMutualInfo_eq_of_map_empty hf0]

/-- Submodular mutual information is symmetric in its two subset arguments. -/
theorem submodularMutualInfo_comm (f : Finset V → ℝ) (A B : Finset V) :
    submodularMutualInfo f A B = submodularMutualInfo f B A := by
  simp only [submodularMutualInfo_def, Finset.union_comm A B]; ring

/-- Chain-rule decomposition $f(A \cup B) = f(B) + H_f(A \mid B)$ using canonical
`InformationTheory.condRank`. -/
theorem eq_add_condRank (f : Finset V → ℝ) (A B : Finset V) :
    f (A ∪ B) = f B + condRank f A B := by
  simp only [condRank_def]; ring

/-- Representation of submodular mutual information as a reduction in conditional gain:
$I_f(A; B) = f(A) - H_f(A \mid B)$. -/
theorem submodularMutualInfo_eq_sub_condRank (f : Finset V → ℝ) (A B : Finset V) :
    submodularMutualInfo f A B = f A - condRank f A B := by
  simp only [submodularMutualInfo_def, condRank_def]; ring

/-- Chain rule for submodular mutual information:
$I_f(A_1 \cup A_2; B) = I_f(A_1; B) + I_f(A_2; B \mid A_1)$. -/
theorem submodularMutualInfo_union_left (f : Finset V → ℝ) (A₁ A₂ B : Finset V) :
    submodularMutualInfo f (A₁ ∪ A₂) B =
      submodularMutualInfo f A₁ B + submodCondMutualInfo f A₂ B A₁ := by
  have h1 : A₂ ∪ A₁ = A₁ ∪ A₂ := Finset.union_comm A₂ A₁
  have h2 : B ∪ A₁ = A₁ ∪ B := Finset.union_comm B A₁
  have h3 : A₂ ∪ B ∪ A₁ = A₁ ∪ A₂ ∪ B := by
    rw [Finset.union_comm (A₂ ∪ B) A₁, Finset.union_assoc]
  simp only [submodularMutualInfo_def, submodCondMutualInfo_eq, h1, h2, h3]; ring

/-- Conditioning on the empty set reduces `InformationTheory.submodCondMutualInfo` to
`submodularMutualInfo` when $f(\emptyset) = 0$. -/
theorem submodCondMutualInfo_empty_right_eq {f : Finset V → ℝ} (hf0 : f ∅ = 0)
    (A B : Finset V) :
    submodCondMutualInfo f A B ∅ = submodularMutualInfo f A B := by
  rw [submodularMutualInfo_eq_submodMutualInfo hf0, ← submodMutualInfo_def]

/-- For a polymatroid rank function `f`, submodular mutual information $I_f(A; B)$ is
nonnegative. -/
theorem submodularMutualInfo_nonneg {f : Finset V → ℝ} (hf : IsPolymatroidRank f)
    (A B : Finset V) : 0 ≤ submodularMutualInfo f A B := by
  rw [submodularMutualInfo_eq_submodMutualInfo hf.map_empty]
  exact IsPolymatroidRank.submodMutualInfo_nonneg hf A B

end SubmodularInformationMeasures

/-! ### Sections II & III: Entropic set functions, scaled entropic functions, and Definition 1 -/

section EntropicSetFunctions

/-- A set function `f : Finset I → ℝ` is *entropic up to a positive constant factor* (`c > 0`) if
`fun A ↦ c * f A` is an entropic rank function (`InformationTheory.IsEntropicRank`). -/
def IsScaledEntropicRank {I : Type*} (f : Finset I → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ IsEntropicRank (fun A ↦ c * f A)

/-- Definitional unfolding of `IsScaledEntropicRank`. -/
lemma isScaledEntropicRank_def {I : Type*} (f : Finset I → ℝ) :
    IsScaledEntropicRank f = ∃ c : ℝ, 0 < c ∧ IsEntropicRank (fun A ↦ c * f A) := by rfl

/-- Characterization of `IsScaledEntropicRank`. -/
@[simp, grind =] lemma isScaledEntropicRank_iff {I : Type*} {f : Finset I → ℝ} :
    IsScaledEntropicRank f ↔ ∃ c : ℝ, 0 < c ∧ IsEntropicRank (fun A ↦ c * f A) := by rfl

/-- Every entropic rank function is entropic up to a positive constant factor (`c = 1`). -/
theorem IsEntropicRank.isScaledEntropicRank {I : Type*} {f : Finset I → ℝ}
    (hf : IsEntropicRank f) : IsScaledEntropicRank f :=
  ⟨1, zero_lt_one, by simpa using hf⟩

/-- Every scaled-entropic rank function lies in the almost-entropic closure
$\overline{\Gamma_I^\ast}$ (`InformationTheory.IsAlmostEntropic`). -/
theorem IsScaledEntropicRank.isAlmostEntropic {I : Type*} {f : Finset I → ℝ}
    (hf : IsScaledEntropicRank f) : IsAlmostEntropic f := by
  obtain ⟨c, hc, hcf⟩ := hf
  have hsmul := hcf.isAlmostEntropic.smul (inv_nonneg.mpr hc.le)
  have heq : (c⁻¹ • fun A : Finset I ↦ c * f A) = f := by
    ext A
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  rwa [heq] at hsmul

/-- Every scaled-entropic rank function is a polymatroid rank function
(`InformationTheory.IsPolymatroidRank`). -/
theorem IsScaledEntropicRank.isPolymatroidRank {I : Type*} [DecidableEq I] {f : Finset I → ℝ}
    (hf : IsScaledEntropicRank f) : IsPolymatroidRank f :=
  hf.isAlmostEntropic.isPolymatroidRank

/-- Any finite sum of entropic rank functions is an entropic rank function. -/
theorem isEntropicRank_sum {I α : Type*} (s : Finset α) {f : α → Finset I → ℝ}
    (hf : ∀ a ∈ s, IsEntropicRank (f a)) :
    IsEntropicRank (fun A ↦ ∑ a ∈ s, f a A) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (IsEntropicRank.zero (I := I))
  | @insert a s ha ih =>
    have hadd := (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
    convert hadd using 1
    ext A
    simp [Finset.sum_insert ha]

/-- **Section II strict separation** ($\Gamma_4^\ast \subsetneq \Gamma_4$): there exists a
polymatroid rank function on `Fin 4` that is not entropic (recalling the Zhang–Yeung separation
from `PaperLib.InformationTheory.PolymatroidCone.ZhangYeung`). -/
theorem exists_polymatroid_not_entropic :
    ∃ f : Finset (Fin 4) → ℝ, IsPolymatroidRank f ∧ ¬ IsEntropicRank f :=
  exists_fin_four_isPolymatroidRank_not_isEntropicRank

private lemma shannonEntropyReal_map_of_injective {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSingletonClass β] (ν : Measure α) {g : α → β}
    (hg_meas : Measurable g) (hg_inj : Function.Injective g) :
    shannonEntropyReal (ν.map g) = shannonEntropyReal ν := by
  classical
  rw [shannonEntropyReal_def, shannonEntropyReal_def]
  have hsub : (∑ y : β, Real.negMulLog ((ν.map g).real {y})) =
      ∑ y ∈ Finset.univ.image g, Real.negMulLog ((ν.map g).real {y}) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun y _ hy ↦ ?_).symm
    have hpre : g ⁻¹' ({y} : Set β) = ∅ := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      intro hgx; exact hy (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, hgx⟩)
    simp [Measure.real, Measure.map_apply hg_meas (measurableSet_singleton y), hpre]
  rw [hsub, Finset.sum_image fun x₁ _ x₂ _ h ↦ hg_inj h]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpre : g ⁻¹' ({g x} : Set β) = {x} := by ext x'; simp [hg_inj.eq_iff]
  rw [Measure.real, Measure.map_apply hg_meas (measurableSet_singleton (g x)), hpre, Measure.real]

/-- **Definition 1 equivalence with heterogeneous finite alphabets**: on any finite index type
`I`, a set function `f : Finset I → ℝ` satisfies canonical `InformationTheory.IsEntropicRank f` if
and only if there exist a probability space `(Ω, P)`, per-coordinate finite measurable singleton
alphabets `X : I → Type`, and measurable random variables `U : ∀ i : I, Ω → X i` such that
`f A = subsetEntropyRVReal U P A` for all `A : Finset I`. -/
theorem isEntropicRank_iff_exists_hetero_rv {I : Type*} [Finite I] {f : Finset I → ℝ} :
    IsEntropicRank f ↔
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (X : I → Type) (_ : ∀ i, Fintype (X i)) (_ : ∀ i, MeasurableSpace (X i))
        (_ : ∀ i, MeasurableSingletonClass (X i)) (U : ∀ i : I, Ω → X i),
        (∀ i, Measurable (U i)) ∧ ∀ A : Finset I, f A = subsetEntropyRVReal U P A := by
  classical
  constructor
  · intro hf
    obtain ⟨D, hFinD, _, hMsD, hSgD, Ω, hMsΩ, P, hProbP, V, hV, hf_eq⟩ :=
      isEntropicRank_iff_exists_rv.mp hf
    exact ⟨Ω, hMsΩ, P, hProbP, fun _ ↦ D, fun _ ↦ hFinD, fun _ ↦ hMsD, fun _ ↦ hSgD, V, hV, hf_eq⟩
  · rintro ⟨Ω, hMsΩ, P, hProbP, X, hFinX, hMsX, hSgX, U, hU, hf_eq⟩
    rw [isEntropicRank_iff_exists_rv]
    have _ : Fintype I := Fintype.ofFinite I
    let n : ℕ := Finset.univ.sup (fun i : I ↦ Fintype.card (X i)) + 1
    have hn : 0 < n := Nat.succ_pos _
    have hcard_le : ∀ i : I, Fintype.card (X i) ≤ n := fun i ↦
      Nat.le_succ_of_le (Finset.le_sup (f := fun j : I ↦ Fintype.card (X j)) (Finset.mem_univ i))
    let ι : ∀ i : I, X i → Fin n := fun i x ↦ Fin.castLE (hcard_le i) (Fintype.equivFin (X i) x)
    have hι_inj : ∀ i : I, Function.Injective (ι i) := fun i ↦
      (Fin.castLE_injective (hcard_le i)).comp (Fintype.equivFin (X i)).injective
    let V : I → Ω → Fin n := fun i ω ↦ ι i (U i ω)
    have hV : ∀ i : I, Measurable (V i) := fun i ↦
      (Measurable.of_discrete (f := ι i)).comp (hU i)
    refine ⟨Fin n, inferInstance, ⟨⟨0, hn⟩⟩, inferInstance, inferInstance,
      Ω, hMsΩ, P, hProbP, V, hV, fun A ↦ ?_⟩
    rw [hf_eq A, subsetEntropyRVReal_eq_shannonEntropyRVReal,
      subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVReal_def,
      shannonEntropyRVReal_def]
    let g : (∀ i : ↥A, X i.1) → (∀ _ : ↥A, Fin n) := fun z i ↦ ι i.1 (z i)
    have hg_meas : Measurable g := Measurable.of_discrete
    have hg_inj : Function.Injective g := fun z₁ z₂ hz ↦ by
      funext i; exact hι_inj i.1 (congrFun hz i)
    have hUA : Measurable (fun ω (i : ↥A) ↦ U i.1 ω) := measurable_pi_iff.mpr fun i ↦ hU i.1
    have hmap : (P.map fun ω (i : ↥A) ↦ V i.1 ω) = (P.map fun ω (i : ↥A) ↦ U i.1 ω).map g := by
      rw [Measure.map_map hg_meas hUA]; rfl
    rw [hmap, shannonEntropyReal_map_of_injective _ hg_meas hg_inj]

end EntropicSetFunctions

/-! ### Exact reduction of SIM primitives to classical Shannon information measures -/

section SimToShannonBridge

variable {Ω I : Type*} [MeasurableSpace Ω] [DecidableEq I]
  {X : I → Type*} [∀ i, Fintype (X i)] [∀ i, MeasurableSpace (X i)]
  [∀ i, MeasurableSingletonClass (X i)]

/-- Joint Shannon entropy of a pair of coordinate tuples `((U_i)_{i ∈ A}, (U_j)_{j ∈ B})` equals the
subset joint entropy `subsetEntropyRVReal U P (A ∪ B)` of their union (eliminating duplicate
coordinates). -/
theorem shannonEntropyRVReal_pair_restrict_eq_subsetEntropyRVReal
    {U : ∀ i : I, Ω → X i} {P : Measure Ω}
    (hU : ∀ i, Measurable (U i)) (A B : Finset I) :
    shannonEntropyRVReal (fun ω ↦ (fun i : ↥A ↦ U i.1 ω, fun j : ↥B ↦ U j.1 ω)) P =
      subsetEntropyRVReal U P (A ∪ B) := by
  rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVReal_def,
    shannonEntropyRVReal_def]
  let g : (∀ k : ↥(A ∪ B), X k.1) → (∀ i : ↥A, X i.1) × (∀ j : ↥B, X j.1) :=
    fun z ↦ (fun i ↦ z ⟨i.1, Finset.mem_union_left B i.2⟩,
      fun j ↦ z ⟨j.1, Finset.mem_union_right A j.2⟩)
  have hg_meas : Measurable g :=
    (measurable_pi_iff.mpr fun i : ↥A ↦
      measurable_pi_apply (⟨i.1, Finset.mem_union_left B i.2⟩ : ↥(A ∪ B))).prodMk
      (measurable_pi_iff.mpr fun j : ↥B ↦
        measurable_pi_apply (⟨j.1, Finset.mem_union_right A j.2⟩ : ↥(A ∪ B)))
  have hg_inj : Function.Injective g := fun z₁ z₂ hz ↦ by
    ext ⟨k, hk⟩
    rcases Finset.mem_union.mp hk with hkA | hkB
    · exact congrFun (congrArg Prod.fst hz) ⟨k, hkA⟩
    · exact congrFun (congrArg Prod.snd hz) ⟨k, hkB⟩
  have hUX : Measurable (fun ω (k : ↥(A ∪ B)) ↦ U k.1 ω) :=
    measurable_pi_iff.mpr fun k ↦ hU k.1
  have hcomp : (P.map fun ω ↦ (fun i : ↥A ↦ U i.1 ω, fun j : ↥B ↦ U j.1 ω)) =
      (P.map fun ω (k : ↥(A ∪ B)) ↦ U k.1 ω).map g := by
    rw [Measure.map_map hg_meas hUX]; rfl
  rw [hcomp, shannonEntropyReal_map_of_injective _ hg_meas hg_inj]

/-- **SIM-to-Shannon bridge for submodular mutual information** (Sections I.C and III): for any
entropic set function $f(A) = H(U_A)$, submodular mutual information $I_f(A; B)$ coincides with
classical Shannon mutual information $I(U_A; U_B)$. -/
theorem submodularMutualInfo_subsetEntropyRVReal_eq_mutualInfoRV
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, Measurable (U i)) (A B : Finset I) :
    submodularMutualInfo (subsetEntropyRVReal U P) A B =
      (mutualInfoRV (fun ω (i : ↥A) ↦ U i.1 ω) (fun ω (j : ↥B) ↦ U j.1 ω) P).toReal := by
  have hUA : AEMeasurable (fun ω (i : ↥A) ↦ U i.1 ω) P :=
    (measurable_pi_iff.mpr fun i ↦ hU i.1).aemeasurable
  have hUB : AEMeasurable (fun ω (j : ↥B) ↦ U j.1 ω) P :=
    (measurable_pi_iff.mpr fun j ↦ hU j.1).aemeasurable
  rw [toReal_mutualInfoRV_eq_add_sub_joint hUA hUB, submodularMutualInfo_def,
    subsetEntropyRVReal_eq_shannonEntropyRVReal U P A,
    subsetEntropyRVReal_eq_shannonEntropyRVReal U P B,
    shannonEntropyRVReal_pair_restrict_eq_subsetEntropyRVReal hU A B]

/-- **SIM-to-Shannon bridge for submodular conditional gain** (Sections I.C and III): for any
entropic set function $f(A) = H(U_A)$, conditional gain $H_f(A \mid B)$ (`condRank`) coincides with
classical conditional Shannon entropy $H(U_A \mid U_B)$. -/
theorem condRank_subsetEntropyRVReal_eq_condEntropyRVReal
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, Measurable (U i)) (A B : Finset I) :
    condRank (subsetEntropyRVReal U P) A B =
      condEntropyRVReal (fun ω (i : ↥A) ↦ U i.1 ω) (fun ω (j : ↥B) ↦ U j.1 ω) P := by
  have hUA : AEMeasurable (fun ω (i : ↥A) ↦ U i.1 ω) P :=
    (measurable_pi_iff.mpr fun i ↦ hU i.1).aemeasurable
  have hUB : AEMeasurable (fun ω (j : ↥B) ↦ U j.1 ω) P :=
    (measurable_pi_iff.mpr fun j ↦ hU j.1).aemeasurable
  have hchain := shannonEntropyRVReal_prod_eq_right hUA hUB
  rw [shannonEntropyRVReal_pair_restrict_eq_subsetEntropyRVReal hU A B,
    ← subsetEntropyRVReal_eq_shannonEntropyRVReal U P B] at hchain
  rw [condRank_def]; linarith

/-- **SIM-to-Shannon bridge for submodular conditional mutual information** (Sections I.C and III):
for any entropic set function $f(A) = H(U_A)$, submodular conditional mutual information
$I_f(A; B \mid C)$ (`submodCondMutualInfo`) coincides with classical conditional mutual information
$I(U_A; U_B \mid U_C)$. -/
theorem submodCondMutualInfo_subsetEntropyRVReal_eq_condMutualInfoRVReal
    {U : ∀ i : I, Ω → X i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, Measurable (U i)) (A B C : Finset I) :
    submodCondMutualInfo (subsetEntropyRVReal U P) A B C =
      condMutualInfoRVReal (fun ω (i : ↥A) ↦ U i.1 ω) (fun ω (j : ↥B) ↦ U j.1 ω)
        (fun ω (k : ↥C) ↦ U k.1 ω) P := by
  have hUAB : condEntropyRVReal
      (fun ω ↦ (fun i : ↥A ↦ U i.1 ω, fun j : ↥B ↦ U j.1 ω)) (fun ω (k : ↥C) ↦ U k.1 ω) P =
      condRank (subsetEntropyRVReal U P) (A ∪ B) C := by
    have hUA : AEMeasurable (fun ω (i : ↥A) ↦ U i.1 ω) P :=
      (measurable_pi_iff.mpr fun i ↦ hU i.1).aemeasurable
    have hUB : AEMeasurable (fun ω (j : ↥B) ↦ U j.1 ω) P :=
      (measurable_pi_iff.mpr fun j ↦ hU j.1).aemeasurable
    have hUC : AEMeasurable (fun ω (k : ↥C) ↦ U k.1 ω) P :=
      (measurable_pi_iff.mpr fun k ↦ hU k.1).aemeasurable
    have hchain := shannonEntropyRVReal_prod_eq_right (hUA.prodMk hUB) hUC
    have htriple : shannonEntropyRVReal
        (fun ω ↦ ((fun i : ↥A ↦ U i.1 ω, fun j : ↥B ↦ U j.1 ω), fun k : ↥C ↦ U k.1 ω)) P =
        subsetEntropyRVReal U P (A ∪ B ∪ C) := by
      rw [subsetEntropyRVReal_eq_shannonEntropyRVReal, shannonEntropyRVReal_def,
        shannonEntropyRVReal_def]
      let g : (∀ m : ↥(A ∪ B ∪ C), X m.1) →
          ((∀ i : ↥A, X i.1) × (∀ j : ↥B, X j.1)) × (∀ k : ↥C, X k.1) :=
        fun z ↦ ((fun i ↦ z ⟨i.1, Finset.mem_union_left C (Finset.mem_union_left B i.2)⟩,
          fun j ↦ z ⟨j.1, Finset.mem_union_left C (Finset.mem_union_right A j.2)⟩),
          fun k ↦ z ⟨k.1, Finset.mem_union_right (A ∪ B) k.2⟩)
      have hg_meas : Measurable g :=
        ((measurable_pi_iff.mpr fun i : ↥A ↦
            measurable_pi_apply
              (⟨i.1, Finset.mem_union_left C (Finset.mem_union_left B i.2)⟩ :
                ↥(A ∪ B ∪ C))).prodMk
          (measurable_pi_iff.mpr fun j : ↥B ↦
            measurable_pi_apply
              (⟨j.1, Finset.mem_union_left C (Finset.mem_union_right A j.2)⟩ :
                ↥(A ∪ B ∪ C)))).prodMk
          (measurable_pi_iff.mpr fun k : ↥C ↦
            measurable_pi_apply (⟨k.1, Finset.mem_union_right (A ∪ B) k.2⟩ : ↥(A ∪ B ∪ C)))
      have hg_inj : Function.Injective g := fun z₁ z₂ hz ↦ by
        ext ⟨m, hm⟩
        rcases Finset.mem_union.mp hm with hmAB | hmC
        · rcases Finset.mem_union.mp hmAB with hmA | hmB
          · exact congrFun (congrArg Prod.fst (congrArg Prod.fst hz)) ⟨m, hmA⟩
          · exact congrFun (congrArg Prod.snd (congrArg Prod.fst hz)) ⟨m, hmB⟩
        · exact congrFun (congrArg Prod.snd hz) ⟨m, hmC⟩
      have hUX : Measurable (fun ω (m : ↥(A ∪ B ∪ C)) ↦ U m.1 ω) :=
        measurable_pi_iff.mpr fun m ↦ hU m.1
      have hcomp :
          (P.map fun ω ↦ ((fun i : ↥A ↦ U i.1 ω, fun j : ↥B ↦ U j.1 ω),
            fun k : ↥C ↦ U k.1 ω)) =
          (P.map fun ω (m : ↥(A ∪ B ∪ C)) ↦ U m.1 ω).map g := by
        rw [Measure.map_map hg_meas hUX]; rfl
      rw [hcomp, shannonEntropyReal_map_of_injective _ hg_meas hg_inj]
    rw [htriple, ← subsetEntropyRVReal_eq_shannonEntropyRVReal U P C] at hchain
    rw [condRank_def]; linarith
  rw [condMutualInfoRVReal_def,
    ← condRank_subsetEntropyRVReal_eq_condEntropyRVReal hU A C,
    ← condRank_subsetEntropyRVReal_eq_condEntropyRVReal hU B C, hUAB,
    submodCondMutualInfo_eq, condRank_def, condRank_def, condRank_def]
  ring

/-- **Implication for SIM (Sections I.C and III)**: for every entropic rank function `f` on a
finite ground set `I`, there exist discrete random variables `(U_i)_{i ∈ I}` on a probability space
`(Ω, P)` realizing `f` for which `submodularMutualInfo`, `condRank`, and `submodCondMutualInfo`
coincide with classical Shannon mutual information, conditional entropy, and conditional mutual
information. -/
theorem IsEntropicRank.exists_rv_sim_eq_shannon {J : Type*} [Finite J] [DecidableEq J]
    {f : Finset J → ℝ} (hf : IsEntropicRank f) :
    ∃ (D : Type) (_ : Fintype D) (_ : Nonempty D) (_ : MeasurableSpace D)
      (_ : MeasurableSingletonClass D) (Ω : Type) (_ : MeasurableSpace Ω)
      (P : Measure Ω) (_ : IsProbabilityMeasure P) (U : J → Ω → D),
      (∀ i, Measurable (U i)) ∧
      (∀ A : Finset J, f A = subsetEntropyRVReal U P A) ∧
      (∀ A B : Finset J, submodularMutualInfo f A B =
        (mutualInfoRV (fun ω (i : ↥A) ↦ U i.1 ω) (fun ω (j : ↥B) ↦ U j.1 ω) P).toReal) ∧
      (∀ A B : Finset J, condRank f A B =
        condEntropyRVReal (fun ω (i : ↥A) ↦ U i.1 ω) (fun ω (j : ↥B) ↦ U j.1 ω) P) ∧
      (∀ A B C : Finset J, submodCondMutualInfo f A B C =
        condMutualInfoRVReal (fun ω (i : ↥A) ↦ U i.1 ω) (fun ω (j : ↥B) ↦ U j.1 ω)
          (fun ω (k : ↥C) ↦ U k.1 ω) P) := by
  obtain ⟨D, hFinD, hNeD, hMsD, hSgD, Ω, hMsΩ, P, hProbP, U, hU, hf_eq⟩ :=
    isEntropicRank_iff_exists_rv.mp hf
  refine ⟨D, hFinD, hNeD, hMsD, hSgD, Ω, hMsΩ, P, hProbP, U, hU, hf_eq, ?_, ?_, ?_⟩
  · intro A B
    rw [funext hf_eq]
    exact submodularMutualInfo_subsetEntropyRVReal_eq_mutualInfoRV hU A B
  · intro A B
    rw [funext hf_eq]
    exact condRank_subsetEntropyRVReal_eq_condEntropyRVReal hU A B
  · intro A B C
    rw [funext hf_eq]
    exact submodCondMutualInfo_subsetEntropyRVReal_eq_condMutualInfoRVReal hU A B C

end SimToShannonBridge

/-! ### Independent-component realization engine and positive modular functions -/

section IndependentComponentEngine

/-- **Master independent-component entropic realization theorem** (Section III): for any finite
types `I, T`, nonnegative real weights `w : T → ℝ` (`∀ t, 0 ≤ w t`), and subset assignment
`S : I → Finset T`, the set function `A ↦ ∑ t ∈ A.biUnion S, w t` is an entropic rank function
(`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_biUnion_sum {I T : Type*} [Finite I] [Finite T] [DecidableEq T]
    {w : T → ℝ} (hw : ∀ t, 0 ≤ w t) (S : I → Finset T) :
    IsEntropicRank (fun A : Finset I ↦ ∑ t ∈ A.biUnion S, w t) :=
  by simpa [pullbackProfile_def] using (isEntropicRank_modular w hw).pullbackProfile S

/-- **Modular set function** $f(A) := \sum_{i \in A} w_i$ (Section II.A). -/
def modularSetFn {I : Type*} (w : I → ℝ) (A : Finset I) : ℝ :=
  ∑ i ∈ A, w i

/-- Definitional unfolding of `modularSetFn`. -/
lemma modularSetFn_def {I : Type*} (w : I → ℝ) (A : Finset I) :
    modularSetFn w A = ∑ i ∈ A, w i := by rfl

/-- Evaluation of `modularSetFn` on the empty set. -/
@[simp, grind =] lemma modularSetFn_empty {I : Type*} (w : I → ℝ) :
    modularSetFn w ∅ = 0 := by simp [modularSetFn_def]

/-- Evaluation of `modularSetFn` on a singleton `{i}`. -/
@[simp, grind =] lemma modularSetFn_singleton {I : Type*} (w : I → ℝ) (i : I) :
    modularSetFn w {i} = w i := by simp [modularSetFn_def]

/-- **Positive modular set functions are entropic** (Section II.A): for any finite ground set `I`
and nonnegative real weights `w : I → ℝ` (`∀ i, 0 ≤ w i`), `modularSetFn w` is an entropic rank
function (`InformationTheory.IsEntropicRank`). -/
theorem isEntropicRank_modularSetFn {I : Type*} [Finite I] {w : I → ℝ}
    (hw : ∀ i, 0 ≤ w i) : IsEntropicRank (modularSetFn w) := by
  exact isEntropicRank_modular w hw

end IndependentComponentEngine

end Papers.arxiv_2601_12724

end
