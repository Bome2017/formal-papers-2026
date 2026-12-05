module

public import Papers.arxiv_2604_13089.NonstandardModel
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Real.Cardinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Transfinite Decomposition of Nonstandard Numbers

This module formalizes Section 3 of Alexander Shnirelman's paper *On the Structure of Asymptotic
Space of the Lobachevsky Plane* (`arXiv:2604.13089v1`, `main.tex:370–464`):
- **Hirshfeld's global well-ordering $\prec$** on $K = {}^*\mathbb{R}$ (`main.tex:374`): fixing a
  bijection $\varphi : K \simeq \{\alpha < |K|\}$ into the initial ordinal `(#K).ord` induces a
  canonical minimal-element selector `hirshfeldMin` on every nonempty subset of $K$.
- **Ordered group of Archimedean classes $\Lambda$** (`main.tex:376–378`): realized as
  `ArchClassGroup K := (ArchimedeanClass K)ᵒᵈ` with class map `archClassOf`,
  unit class $\lambda_0 = \mathrm{archClassOne}\ K$ with $a_{\lambda_0} = 1$ (`main.tex:459`),
  and $\prec$-minimal representatives $a_\lambda = \mathrm{archRep}\ K\ \lambda$.
- **Transfinite spectral decomposition** (`main.tex:380–416`): defined by ordinal recursion via
  `Ordinal.limitRecOn`, producing partial sums $s_\alpha$, remainders $x_\alpha = x - s_\alpha$,
  strictly decreasing classes $\lambda_\alpha \in \Lambda$, real coefficients
  $c_\alpha \in \mathbb{R}$, spectrum $\mathrm{spec}(x)$, and spectral coefficient function
  $f_x(\lambda)$ (`(3.4)`).
- **Lemma 3.1** (`decomposition_unique`): every $x \in {}^*\mathbb{R}$ is uniquely determined by its
  transfinite sequence $(c_\alpha, \lambda_\alpha)$.
- **Theorem 3.1** (`card_spectrumSet_lt`): $|\mathrm{spec}(x)| < |{}^*\mathbb{R}|$ for every
  $x \in {}^*\mathbb{R}$.
- **Nonstandard circle ${}^*S^1$ decomposition** (`main.tex:457–463`): decomposition of
  $\theta \in {}^*S^1$ into $c_0 \in S^1$ at $\lambda_0$ and infinitesimal spectral components for
  $\lambda < \lambda_0$.

## Main declarations

- `Papers.«arxiv-2604.13089».hirshfeldOrd`, `Papers.«arxiv-2604.13089».hirshfeldMin`:
  Hirshfeld's initial-ordinal well-ordering and minimal selector on $K$.
- `Papers.«arxiv-2604.13089».ArchClassGroup`, `Papers.«arxiv-2604.13089».archClassOf`,
  `Papers.«arxiv-2604.13089».archRep`: Archimedean class group $\Lambda$ and representatives
  $a_\lambda$.
- `Papers.«arxiv-2604.13089».partialSumSeq`, `Papers.«arxiv-2604.13089».remSeq`,
  `Papers.«arxiv-2604.13089».classSeq`, `Papers.«arxiv-2604.13089».coeffSeq`,
  `Papers.«arxiv-2604.13089».spectrumSet`, `Papers.«arxiv-2604.13089».spectralCoeff`:
  transfinite decomposition equations `(3.1)–(3.4)`.
- `Papers.«arxiv-2604.13089».decomposition_unique`: **Lemma 3.1**.
- `Papers.«arxiv-2604.13089».card_spectrumSet_lt`: **Theorem 3.1**.
- `Papers.«arxiv-2604.13089».NonstandardCircle`, `Papers.«arxiv-2604.13089».circleStdPart`,
  `Papers.«arxiv-2604.13089».circleInfinitesimalPart`,
  `Papers.«arxiv-2604.13089».circleSpectralCoeff`: ${}^*S^1$ decomposition (`main.tex:457–463`).

## Source correspondence

- `main.tex`, Section 3
  (`Decomposition of a nonstandard number`, lines 370–464): Lemma 3.1 (`main.tex:418`),
  Theorem 3.1 (`main.tex:434`), and ${}^*S^1$ (`main.tex:457–463`).
-/

@[expose] public section

open ArchimedeanClass Ordinal Cardinal

namespace Papers.arxiv_2604_13089

/-! ### Hirshfeld's Initial-Ordinal Well-Ordering on `K` (`main.tex:374`) -/

/-- Fixed bijection $\varphi : K \to \{\alpha < |K|\}$ into the initial ordinal `(#K).ord`
(`main.tex:374`). -/
noncomputable def hirshfeldOrd (K : Type*) : K → Ordinal :=
  let e : K ≃ (#K).ord.ToType :=
    Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (#K)).symm)
  fun x ↦ Ordinal.typein (α := (#K).ord.ToType) (· < ·) (e x)

theorem hirshfeldOrd_injective (K : Type*) : Function.Injective (hirshfeldOrd K) := by
  dsimp [hirshfeldOrd]
  intro x y hxy
  set e : K ≃ (#K).ord.ToType :=
    Classical.choice (Cardinal.eq.mp (Cardinal.mk_ord_toType (#K)).symm)
  have hnot1 : ¬ e x < e y := fun h ↦ by
    have hlt := (Ordinal.typein_lt_typein (· < ·)).mpr h
    exact absurd hxy hlt.ne
  have hnot2 : ¬ e y < e x := fun h ↦ by
    have hlt := (Ordinal.typein_lt_typein (· < ·)).mpr h
    exact absurd hxy.symm hlt.ne
  exact e.injective (le_antisymm (not_lt.mp hnot2) (not_lt.mp hnot1))

theorem hirshfeldOrd_lt_ord (K : Type*) (x : K) : hirshfeldOrd K x < (#K).ord :=
  Ordinal.typein_lt_self _

theorem card_hirshfeldOrd_lt (K : Type*) (x : K) : (hirshfeldOrd K x).card < #K :=
  Cardinal.lt_ord.mp (hirshfeldOrd_lt_ord K x)

/-- The $\prec$-minimal element of a nonempty subset $S \subseteq K$ (`main.tex:374`). -/
noncomputable def hirshfeldMin {K : Type*} (S : Set K) (hS : S.Nonempty) : K :=
  Classical.choose (csInf_mem (hS.image (hirshfeldOrd K)))

theorem hirshfeldMin_mem {K : Type*} (S : Set K) (hS : S.Nonempty) :
    hirshfeldMin S hS ∈ S :=
  (Classical.choose_spec (csInf_mem (hS.image (hirshfeldOrd K)))).1

theorem hirshfeldMin_ord_eq {K : Type*} (S : Set K) (hS : S.Nonempty) :
    hirshfeldOrd K (hirshfeldMin S hS) = sInf (hirshfeldOrd K '' S) :=
  (Classical.choose_spec (csInf_mem (hS.image (hirshfeldOrd K)))).2

theorem hirshfeldMin_le {K : Type*} {S : Set K} (hS : S.Nonempty) {y : K} (hy : y ∈ S) :
    hirshfeldOrd K (hirshfeldMin S hS) ≤ hirshfeldOrd K y := by
  rw [hirshfeldMin_ord_eq]
  exact csInf_le' ⟨y, hy, rfl⟩

theorem hirshfeldMin_lt {K : Type*} {S : Set K} (hS : S.Nonempty) {y : K} (hy : y ∈ S)
    (hne : y ≠ hirshfeldMin S hS) :
    hirshfeldOrd K (hirshfeldMin S hS) < hirshfeldOrd K y :=
  lt_of_le_of_ne (hirshfeldMin_le hS hy) (fun h ↦ hne (hirshfeldOrd_injective K h.symm))

/-! ### Ordered Group of Archimedean Classes `Λ` and Representatives `a_λ` (`main.tex:376–378`) -/

/-- Shnirelman's ordered group $\Lambda = {}^*\mathbb{R}^\times / {\sim}$ (`main.tex:376`),
realized as the order dual `(ArchimedeanClass K)ᵒᵈ` so that $\lambda(x) < \lambda(y)$ when
$0 < |x| < |y|$ in distinct Archimedean classes. -/
abbrev ArchClassGroup (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] :=
  (ArchimedeanClass K)ᵒᵈ

section ArchimedeanClasses

/-- Projection $\lambda : K \to \Lambda$ sending $x$ to its Archimedean class (`main.tex:376`). -/
def archClassOf {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] (x : K) :
    ArchClassGroup K :=
  OrderDual.toDual (ArchimedeanClass.mk x)

/-- Definitional unfolding of `archClassOf`. -/
theorem archClassOf_def {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K] (x : K) :
    archClassOf x = OrderDual.toDual (ArchimedeanClass.mk x) :=
  rfl

/-- The unit Archimedean class $\lambda_0 = \lambda(1)$ of finite non-infinitesimal numbers
(`main.tex:459`). -/
def archClassOne (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] : ArchClassGroup K :=
  OrderDual.toDual 0

/-- Definitional unfolding of `archClassOne`. -/
theorem archClassOne_def (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] :
    archClassOne K = OrderDual.toDual 0 :=
  rfl

section

variable {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]

theorem archClassOf_lt_iff {x y : K} :
    archClassOf x < archClassOf y ↔ ArchimedeanClass.mk y < ArchimedeanClass.mk x :=
  Iff.rfl

theorem abs_lt_of_archClassOf_lt {x y : K} (h : archClassOf x < archClassOf y) :
    |x| < |y| := by
  rw [archClassOf_lt_iff] at h
  by_contra hnot
  push Not at hnot
  exact h.not_ge ⟨1, by simpa using hnot⟩

theorem archClassOf_eq_bot_iff {x : K} :
    archClassOf x = (⊥ : ArchClassGroup K) ↔ x = 0 :=
  ArchimedeanClass.mk_eq_top_iff

end

/-- Canonical representative $a_\lambda \in \lambda$ (`main.tex:378, 459`): $a_{\lambda_0} = 1$,
and for $\lambda \ne \lambda_0$, $a_\lambda$ is the $\prec$-minimal nonzero element of class
$\lambda$. -/
noncomputable def archRep (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]
    (l : ArchClassGroup K) : K :=
  @ite K (l = archClassOne K) (Classical.propDecidable _) 1
    (@dite K (∃ y : K, y ≠ 0 ∧ archClassOf y = l) (Classical.propDecidable _)
      (fun h ↦ hirshfeldMin {y : K | y ≠ 0 ∧ archClassOf y = l} h) (fun _ ↦ 0))

theorem archRep_one (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] :
    archRep K (archClassOne K) = 1 := by
  classical
  simp [archRep]

section

variable {K : Type*} [LinearOrder K] [Field K] [IsOrderedRing K]

theorem archRep_ne_zero_of_ne_bot {l : ArchClassGroup K} (hl : l ≠ ⊥) :
    archRep K l ≠ 0 := by
  classical
  dsimp [archRep]
  by_cases h1 : l = archClassOne K
  · rw [ite_eq_left h1]; exact one_ne_zero
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ y : K, y ≠ 0 ∧ archClassOf y = l
    · rw [dite_eq_left h2]
      exact (hirshfeldMin_mem {y : K | y ≠ 0 ∧ archClassOf y = l} h2).1
    · exfalso
      obtain ⟨z, hz⟩ := ArchimedeanClass.mk_surjective (M := K) (OrderDual.ofDual l)
      have hz0 : z ≠ 0 := by
        intro h0
        apply hl
        apply OrderDual.ofDual.injective
        rw [← hz, h0, ArchimedeanClass.mk_zero]
        rfl
      exact h2 ⟨z, hz0, OrderDual.ofDual.injective hz⟩

theorem archClassOf_archRep_of_ne_bot {l : ArchClassGroup K} (hl : l ≠ ⊥) :
    archClassOf (archRep K l) = l := by
  classical
  dsimp [archRep]
  by_cases h1 : l = archClassOne K
  · rw [ite_eq_left h1, h1]; rfl
  · rw [ite_eq_right h1]
    by_cases h2 : ∃ y : K, y ≠ 0 ∧ archClassOf y = l
    · rw [dite_eq_left h2]
      exact (hirshfeldMin_mem {y : K | y ≠ 0 ∧ archClassOf y = l} h2).2
    · exfalso
      obtain ⟨z, hz⟩ := ArchimedeanClass.mk_surjective (M := K) (OrderDual.ofDual l)
      have hz0 : z ≠ 0 := by
        intro h0
        apply hl
        apply OrderDual.ofDual.injective
        rw [← hz, h0, ArchimedeanClass.mk_zero]
        rfl
      exact h2 ⟨z, hz0, OrderDual.ofDual.injective hz⟩

theorem mk_div_archRep_eq_zero {x : K} (hx : x ≠ 0) :
    ArchimedeanClass.mk (x / archRep K (archClassOf x)) = 0 := by
  have hl : archClassOf x ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hx
  have hrep0 : archRep K (archClassOf x) ≠ 0 := archRep_ne_zero_of_ne_bot hl
  have hrep_pos : 0 < |archRep K (archClassOf x)| := abs_pos.mpr hrep0
  have hrep_class : ArchimedeanClass.mk (archRep K (archClassOf x)) = ArchimedeanClass.mk x :=
    congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, |x| ≤ m • |archRep K (archClassOf x)| :=
    ArchimedeanClass.mk_le_mk.mp hrep_class.le
  obtain ⟨n, hn⟩ : ∃ n : ℕ, |archRep K (archClassOf x)| ≤ n • |x| :=
    ArchimedeanClass.mk_le_mk.mp hrep_class.ge
  apply le_antisymm
  · rw [← ArchimedeanClass.mk_one]
    refine ArchimedeanClass.mk_le_mk.mpr ⟨n, ?_⟩
    rw [abs_one, abs_div, _root_.nsmul_eq_mul, mul_div_assoc', le_div_iff₀ hrep_pos, one_mul]
    simpa [_root_.nsmul_eq_mul] using hn
  · rw [← ArchimedeanClass.mk_one]
    refine ArchimedeanClass.mk_le_mk.mpr ⟨m, ?_⟩
    rw [abs_div, abs_one, _root_.nsmul_eq_mul, mul_one, div_le_iff₀ hrep_pos]
    simpa [_root_.nsmul_eq_mul] using hm

private theorem mk_lt_mk_mul_of_pos_of_ne_zero {u x : K} (hu : 0 < ArchimedeanClass.mk u)
    (hx : x ≠ 0) :
    ArchimedeanClass.mk x < ArchimedeanClass.mk (u * x) := by
  rw [lt_iff_not_ge, ArchimedeanClass.mk_le_mk]
  rintro ⟨n, hn⟩
  rw [abs_mul, _root_.nsmul_eq_mul] at hn
  have h1 : |x| ≤ ((n : K) * |u|) * |x| := by simpa [mul_assoc] using hn
  have h2 : 1 ≤ (n : K) * |u| := le_of_mul_le_mul_right (by simpa using h1) (abs_pos.mpr hx)
  exact hu.not_ge (ArchimedeanClass.mk_one (R := K) ▸
    ArchimedeanClass.mk_le_mk.mpr ⟨n, by simpa [_root_.nsmul_eq_mul] using h2⟩)

variable [NonstandardRealExt K]

/-- One step of the decomposition `(3.1)`: for $x \ne 0$ with $\lambda = \lambda(x)$ and
$c = \mathrm{st}(x / a_\lambda)$, we have $c \ne 0$, and $x' = x - c \cdot a_\lambda$ is either
$0$ or satisfies $\lambda(x') < \lambda(x)$. -/
theorem step_coeff_ne_zero_and_class_lt {x : K} (hx : x ≠ 0) :
    let l := archClassOf x
    let c := stdPart (x / archRep K l)
    let x' := x - NonstandardRealExt.toReal c * archRep K l
    c ≠ 0 ∧ (x' = 0 ∨ archClassOf x' < l) := by
  intro l c x'
  have hl : l ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hx
  have hrep0 : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl
  have hmk0 : ArchimedeanClass.mk (x / archRep K l) = 0 := mk_div_archRep_eq_zero hx
  have hc0 : c ≠ 0 := mt stdPart_eq_zero.mp (not_not.mpr hmk0)
  refine ⟨hc0, ?_⟩
  rcases eq_or_ne x' 0 with hx'0 | hx'ne
  · exact Or.inl hx'0
  · right
    have hinf : 0 < ArchimedeanClass.mk (x / archRep K l - NonstandardRealExt.toReal c) :=
      NonstandardRealExt.archimedeanClassMk_sub_toReal_stdPart_pos hmk0.ge
    have hx'_eq : x' = (x / archRep K l - NonstandardRealExt.toReal c) * archRep K l := by
      dsimp [x']
      rw [sub_mul, div_mul_cancel₀ _ hrep0]
    have hrep_class : ArchimedeanClass.mk (archRep K l) = ArchimedeanClass.mk x :=
      congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)
    rw [archClassOf_lt_iff, hx'_eq, ← hrep_class]
    exact mk_lt_mk_mul_of_pos_of_ne_zero hinf hrep0

end

end ArchimedeanClasses

/-! ### Transfinite Spectral Decomposition `(3.1)–(3.4)` (`main.tex:380–416`) -/

section AgreeBefore

variable (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K]

/-- Compatibility predicate on ordinals $\beta < \alpha$ defining the set
$X_{(c_\beta, \lambda_\beta), \beta < \alpha}$ at a limit stage (`main.tex:393, 404`). -/
def agreeBefore (α : Ordinal) (sPrev : ∀ β < α, K → K) (x y : K) : Prop :=
  ∀ β (hβ : β < α),
    x - sPrev β hβ x ≠ 0 ∧
    y - sPrev β hβ y ≠ 0 ∧
    archClassOf (y - sPrev β hβ y) = archClassOf (x - sPrev β hβ x) ∧
    stdPart ((y - sPrev β hβ y) / archRep K (archClassOf (y - sPrev β hβ y))) =
      stdPart ((x - sPrev β hβ x) / archRep K (archClassOf (x - sPrev β hβ x)))

theorem agreeBefore_def (α : Ordinal) (sPrev : ∀ β < α, K → K) (x y : K) :
    agreeBefore K α sPrev x y =
      ∀ β (hβ : β < α),
        x - sPrev β hβ x ≠ 0 ∧
        y - sPrev β hβ y ≠ 0 ∧
        archClassOf (y - sPrev β hβ y) = archClassOf (x - sPrev β hβ x) ∧
        stdPart ((y - sPrev β hβ y) / archRep K (archClassOf (y - sPrev β hβ y))) =
          stdPart ((x - sPrev β hβ x) / archRep K (archClassOf (x - sPrev β hβ x))) :=
  rfl

theorem agreeBefore_self (α : Ordinal) (sPrev : ∀ β < α, K → K) {x : K}
    (hnonterm : ∀ β (hβ : β < α), x - sPrev β hβ x ≠ 0) :
    agreeBefore K α sPrev x x :=
  fun β hβ ↦ ⟨hnonterm β hβ, hnonterm β hβ, rfl, rfl⟩

end AgreeBefore

section TransfiniteDecomposition

universe u

variable (K : Type u) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Transfinite sequence of partial sums $s_\alpha(x)$ (`main.tex:382–410`), constructed by
ordinal recursion via `Ordinal.limitRecOn`. Once $x_\beta = x - s_\beta(x) = 0$, the sequence
stabilizes at $s_\alpha(x) = x$. -/
noncomputable def partialSumSeq (α : Ordinal.{u}) : K → K :=
  Ordinal.limitRecOn α
    (fun _ ↦ 0)
    (fun _ sβ x ↦
      @ite K (x - sβ x = 0) (Classical.propDecidable _) (sβ x)
        (let l := archClassOf (x - sβ x)
         let c := stdPart ((x - sβ x) / archRep K l)
         sβ x + NonstandardRealExt.toReal c * archRep K l))
    (fun α _ sPrev x ↦
      @dite K (∃ (β : Ordinal.{u}) (hβ : β < α), x - sPrev β hβ x = 0) (Classical.propDecidable _)
        (fun _ ↦ x)
        (fun hterm ↦
          have hnonterm : ∀ β (hβ : β < α), x - sPrev β hβ x ≠ 0 := by
            intro β hβ h0; exact hterm ⟨β, hβ, h0⟩
          hirshfeldMin {y : K | agreeBefore K α sPrev x y}
            ⟨x, agreeBefore_self K α sPrev hnonterm⟩))

/-- Remainder $x_\alpha = x - s_\alpha(x)$ (`main.tex:383, 399, 408`). -/
noncomputable def remSeq (α : Ordinal.{u}) (x : K) : K :=
  x - partialSumSeq K α x

theorem remSeq_def (α : Ordinal.{u}) (x : K) : remSeq K α x = x - partialSumSeq K α x := rfl

/-- Archimedean class $\lambda_\alpha = \lambda(x_\alpha)$ (`main.tex:383, 399, 409`). -/
noncomputable def classSeq (α : Ordinal.{u}) (x : K) : ArchClassGroup K :=
  archClassOf (remSeq K α x)

theorem classSeq_def (α : Ordinal.{u}) (x : K) :
    classSeq K α x = archClassOf (remSeq K α x) := rfl

/-- Standard real coefficient $c_\alpha = \mathrm{st}(x_\alpha / a_{\lambda_\alpha})$
(`main.tex:383, 399, 409`). -/
noncomputable def coeffSeq (α : Ordinal.{u}) (x : K) : ℝ :=
  stdPart (remSeq K α x / archRep K (classSeq K α x))

theorem coeffSeq_def (α : Ordinal.{u}) (x : K) :
    coeffSeq K α x = stdPart (remSeq K α x / archRep K (classSeq K α x)) := rfl

@[simp]
theorem partialSumSeq_zero (x : K) : partialSumSeq K 0 x = 0 := by
  simp [partialSumSeq]

@[simp]
theorem remSeq_zero (x : K) : remSeq K 0 x = x := by
  simp [remSeq]

theorem partialSumSeq_add_one (β : Ordinal.{u}) (x : K) :
    partialSumSeq K (β + 1) x =
      @ite K (remSeq K β x = 0) (Classical.propDecidable _) (partialSumSeq K β x)
        (partialSumSeq K β x +
          NonstandardRealExt.toReal (coeffSeq K β x) * archRep K (classSeq K β x)) := by
  classical
  dsimp [partialSumSeq, remSeq, coeffSeq, classSeq]
  rw [Ordinal.limitRecOn_add_one β]
  congr

theorem remSeq_add_one (β : Ordinal.{u}) (x : K) :
    remSeq K (β + 1) x =
      @ite K (remSeq K β x = 0) (Classical.propDecidable _) 0
        (remSeq K β x -
          NonstandardRealExt.toReal (coeffSeq K β x) * archRep K (classSeq K β x)) := by
  classical
  rw [remSeq, partialSumSeq_add_one]
  split_ifs with h0
  · exact h0
  · dsimp [remSeq]; ring

theorem partialSumSeq_limit {α : Ordinal.{u}} (hlim : Order.IsSuccLimit α) (x : K) :
    partialSumSeq K α x =
      @dite K (∃ (β : Ordinal.{u}) (_ : β < α), remSeq K β x = 0) (Classical.propDecidable _)
        (fun _ ↦ x)
        (fun hterm ↦
          have hnonterm : ∀ β < α, remSeq K β x ≠ 0 := by
            intro β hβ h0; exact hterm ⟨β, hβ, h0⟩
          hirshfeldMin {y : K | agreeBefore K α (fun β _ ↦ partialSumSeq K β) x y}
            ⟨x, agreeBefore_self K α (fun β _ ↦ partialSumSeq K β) hnonterm⟩) := by
  classical
  dsimp [partialSumSeq, remSeq]
  rw [Ordinal.limitRecOn_limit _ _ _ _ hlim]
  congr

/-- Once `remSeq K β x = 0`, `partialSumSeq K α x = x` and `remSeq K α x = 0` for all
$\alpha \ge \beta$. -/
theorem partialSumSeq_eq_of_remSeq_eq_zero {β α : Ordinal.{u}} (hβα : β ≤ α) {x : K}
    (h0 : remSeq K β x = 0) :
    partialSumSeq K α x = x := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    have hβ0 : β = 0 := le_bot_iff.mp hβα
    subst hβ0
    rw [remSeq_zero] at h0
    simp [h0]
  | add_one γ ih =>
    rcases lt_or_eq_of_le hβα with hlt | rfl
    · have hle : β ≤ γ := Order.lt_add_one_iff.mp hlt
      have hγ0 : remSeq K γ x = 0 := by
        dsimp [remSeq]; rw [ih hle, _root_.sub_self]
      rw [partialSumSeq_add_one, ite_eq_left hγ0, ih hle]
    · dsimp [remSeq] at h0
      exact (sub_eq_zero.mp h0).symm
  | limit γ hlim _ =>
    rcases eq_or_lt_of_le hβα with rfl | hlt
    · dsimp [remSeq] at h0
      exact (sub_eq_zero.mp h0).symm
    · have hex : ∃ (δ : Ordinal.{u}) (_ : δ < γ), remSeq K δ x = 0 := ⟨β, hlt, h0⟩
      rw [partialSumSeq_limit K hlim, dite_eq_left hex]

theorem remSeq_eq_zero_of_le {β α : Ordinal.{u}} (hβα : β ≤ α) {x : K}
    (h0 : remSeq K β x = 0) :
    remSeq K α x = 0 := by
  dsimp [remSeq]
  rw [partialSumSeq_eq_of_remSeq_eq_zero K hβα h0, _root_.sub_self]

/-- If $x$ and $y$ agree in $(c_\beta, \lambda_\beta)$ for all $\beta < \alpha$ (without
terminating before $\alpha$), then their partial sums $s_\alpha(x)$ and $s_\alpha(y)$ coincide. -/
theorem partialSumSeq_eq_of_agree {α : Ordinal.{u}} {x y : K}
    (hagree : ∀ β < α,
      remSeq K β x ≠ 0 ∧ remSeq K β y ≠ 0 ∧
      classSeq K β y = classSeq K β x ∧ coeffSeq K β y = coeffSeq K β x) :
    partialSumSeq K α x = partialSumSeq K α y := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one γ ih =>
    have hγ := hagree γ (lt_add_of_pos_right γ zero_lt_one)
    have hprev : partialSumSeq K γ x = partialSumSeq K γ y :=
      ih fun β hβ ↦ hagree β (hβ.trans (lt_add_of_pos_right γ zero_lt_one))
    rw [partialSumSeq_add_one, partialSumSeq_add_one,
      ite_eq_right hγ.1, ite_eq_right hγ.2.1, hprev, hγ.2.2.1, hγ.2.2.2]
  | limit γ hlim _ =>
    have hnx : ¬ ∃ (β : Ordinal.{u}) (_ : β < γ), remSeq K β x = 0 := by
      rintro ⟨β, hβ, h0⟩; exact (hagree β hβ).1 h0
    have hny : ¬ ∃ (β : Ordinal.{u}) (_ : β < γ), remSeq K β y = 0 := by
      rintro ⟨β, hβ, h0⟩; exact (hagree β hβ).2.1 h0
    rw [partialSumSeq_limit K hlim, partialSumSeq_limit K hlim,
      dite_eq_right hnx, dite_eq_right hny]
    have hset :
        {z : K | agreeBefore K γ (fun β _ ↦ partialSumSeq K β) x z} =
        {z : K | agreeBefore K γ (fun β _ ↦ partialSumSeq K β) y z} := by
      ext z
      simp only [Set.mem_ofPred_eq, agreeBefore]
      constructor
      · intro hxz β hβ
        have h1 := hxz β hβ
        have h2 := hagree β hβ
        dsimp [remSeq, classSeq, coeffSeq] at h2
        exact ⟨h2.2.1, h1.2.1, h1.2.2.1.trans h2.2.2.1.symm, h1.2.2.2.trans h2.2.2.2.symm⟩
      · intro hyz β hβ
        have h1 := hyz β hβ
        have h2 := hagree β hβ
        dsimp [remSeq, classSeq, coeffSeq] at h2
        exact ⟨h2.1, h1.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩
    simp only [hset]

/-- When $x_\beta$ and $y_\beta$ share the same class $\lambda$ and standard real coefficient $c$,
their difference $x_\beta - y_\beta$ is either $0$ or belongs to a strictly smaller Archimedean
class in $\Lambda$. -/
theorem remSeq_sub_class_lt_of_agree {β : Ordinal.{u}} {x y : K}
    (hx : remSeq K β x ≠ 0) (hy : remSeq K β y ≠ 0)
    (hclass : classSeq K β y = classSeq K β x) (hcoeff : coeffSeq K β y = coeffSeq K β x) :
    remSeq K β x - remSeq K β y = 0 ∨
      archClassOf (remSeq K β x - remSeq K β y) < classSeq K β x := by
  rcases eq_or_ne (remSeq K β x - remSeq K β y) 0 with h0 | hne
  · exact Or.inl h0
  · right
    set l := classSeq K β x
    have hl : l ≠ ⊥ := mt archClassOf_eq_bot_iff.mp hx
    have hrep0 : archRep K l ≠ 0 := archRep_ne_zero_of_ne_bot hl
    have hmkx : ArchimedeanClass.mk (remSeq K β x / archRep K l) = 0 :=
      mk_div_archRep_eq_zero hx
    have hmky : ArchimedeanClass.mk (remSeq K β y / archRep K l) = 0 := by
      have : classSeq K β y = l := hclass
      rw [← this]; exact mk_div_archRep_eq_zero hy
    have hinfx : 0 < ArchimedeanClass.mk
        (remSeq K β x / archRep K l - NonstandardRealExt.toReal (coeffSeq K β x)) :=
      NonstandardRealExt.archimedeanClassMk_sub_toReal_stdPart_pos hmkx.ge
    have hinfy : 0 < ArchimedeanClass.mk
        (remSeq K β y / archRep K l - NonstandardRealExt.toReal (coeffSeq K β x)) := by
      have hcl : classSeq K β x = classSeq K β y := hclass.symm
      have hcy : stdPart (remSeq K β y / archRep K l) = coeffSeq K β x := by
        change stdPart (remSeq K β y / archRep K (classSeq K β x)) = coeffSeq K β x
        rw [hcl]; exact hcoeff
      have hinfy' := NonstandardRealExt.archimedeanClassMk_sub_toReal_stdPart_pos hmky.ge
      rwa [hcy] at hinfy'
    have hdiff_quot :
        (remSeq K β x - remSeq K β y) / archRep K l =
        (remSeq K β x / archRep K l - NonstandardRealExt.toReal (coeffSeq K β x)) -
        (remSeq K β y / archRep K l - NonstandardRealExt.toReal (coeffSeq K β x)) := by
      ring
    have hinf_diff : 0 < ArchimedeanClass.mk ((remSeq K β x - remSeq K β y) / archRep K l) := by
      rw [hdiff_quot]
      exact lt_of_lt_of_le (lt_min hinfx hinfy) (ArchimedeanClass.min_le_mk_sub _ _)
    have hdiff_eq :
        remSeq K β x - remSeq K β y =
        ((remSeq K β x - remSeq K β y) / archRep K l) * archRep K l := by
      rw [div_mul_cancel₀ _ hrep0]
    have hrep_class : ArchimedeanClass.mk (archRep K l) = ArchimedeanClass.mk (remSeq K β x) :=
      congrArg OrderDual.ofDual (archClassOf_archRep_of_ne_bot hl)
    dsimp [l, classSeq]
    rw [archClassOf_lt_iff, hdiff_eq, ← hrep_class]
    exact mk_lt_mk_mul_of_pos_of_ne_zero hinf_diff hrep0

/-- Strict decrease of Archimedean classes $\lambda_\gamma(x) < \lambda_\beta(x)$ for
$\beta < \gamma$ (`main.tex:391, 414`). -/
theorem classSeq_strictAnti {β γ : Ordinal.{u}} (hβγ : β < γ) {x : K}
    (hγ : remSeq K γ x ≠ 0) :
    classSeq K γ x < classSeq K β x := by
  induction γ using Ordinal.limitRecOn with
  | zero => exact absurd hβγ (not_lt_of_ge bot_le)
  | add_one δ ih =>
    have hδ : remSeq K δ x ≠ 0 := by
      intro h0; exact hγ (remSeq_eq_zero_of_le K (Order.le_succ δ) h0)
    have hstep : classSeq K (δ + 1) x < classSeq K δ x := by
      have h1 := (step_coeff_ne_zero_and_class_lt (K := K) hδ).2
      have hrem1 : remSeq K (δ + 1) x = remSeq K δ x -
          NonstandardRealExt.toReal (coeffSeq K δ x) * archRep K (classSeq K δ x) := by
        rw [remSeq_add_one, ite_eq_right hδ]
      rcases h1 with h0 | hlt
      · exfalso; apply hγ; rw [hrem1]; exact h0
      · dsimp [classSeq]; rw [hrem1]; exact hlt
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hβγ) with hlt | rfl
    · exact hstep.trans (ih hlt hδ)
    · exact hstep
  | limit δ hlim _ =>
    have hnonterm : ∀ ξ < δ, remSeq K ξ x ≠ 0 := by
      intro ξ hξ h0; exact hγ (remSeq_eq_zero_of_le K hξ.le h0)
    have hnex : ¬ ∃ (ξ : Ordinal.{u}) (_ : ξ < δ), remSeq K ξ x = 0 := by
      rintro ⟨ξ, hξ, h0⟩; exact hnonterm ξ hξ h0
    have hlim_eq : partialSumSeq K δ x =
        hirshfeldMin {y : K | agreeBefore K δ (fun ξ _ ↦ partialSumSeq K ξ) x y}
          ⟨x, agreeBefore_self K δ (fun ξ _ ↦ partialSumSeq K ξ) hnonterm⟩ := by
      rw [partialSumSeq_limit K hlim, dite_eq_right hnex]
    have hs_mem : agreeBefore K δ (fun ξ _ ↦ partialSumSeq K ξ) x (partialSumSeq K δ x) := by
      have hm := hirshfeldMin_mem
        {y : K | agreeBefore K δ (fun ξ _ ↦ partialSumSeq K ξ) x y}
        ⟨x, agreeBefore_self K δ (fun ξ _ ↦ partialSumSeq K ξ) hnonterm⟩
      rw [← hlim_eq] at hm
      exact Set.mem_ofPred_eq.mp hm
    have hagree_β : ∀ ξ < β,
        remSeq K ξ x ≠ 0 ∧ remSeq K ξ (partialSumSeq K δ x) ≠ 0 ∧
        classSeq K ξ (partialSumSeq K δ x) = classSeq K ξ x ∧
        coeffSeq K ξ (partialSumSeq K δ x) = coeffSeq K ξ x :=
      fun ξ hξ ↦ hs_mem ξ (hξ.trans hβγ)
    have hs_β_eq : partialSumSeq K β x = partialSumSeq K β (partialSumSeq K δ x) :=
      partialSumSeq_eq_of_agree K hagree_β
    have hrem_diff : remSeq K δ x = remSeq K β x - remSeq K β (partialSumSeq K δ x) := by
      dsimp [remSeq]
      rw [hs_β_eq]
      ring
    have hβ_agree := hs_mem β hβγ
    rcases remSeq_sub_class_lt_of_agree K hβ_agree.1 hβ_agree.2.1 hβ_agree.2.2.1 hβ_agree.2.2.2 with
      h0 | hlt
    · exfalso; apply hγ; rw [hrem_diff]; exact h0
    · dsimp [classSeq]; rw [hrem_diff]; exact hlt

/-- Every $x \in K$ terminates in at most `(Order.succ #(ArchClassGroup K)).ord` steps
(`main.tex:414`). -/
theorem exists_remSeq_eq_zero (x : K) : ∃ α : Ordinal.{u}, remSeq K α x = 0 := by
  let κ : Ordinal.{u} := (Order.succ #(ArchClassGroup K)).ord
  by_contra hall
  push Not at hall
  have hinj : Function.Injective (fun β : Set.Iio κ ↦ classSeq K β.1 x) := by
    intro a b hab
    rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
    · exact absurd hab (classSeq_strictAnti K hlt (hall b.1)).ne'
    · exact Subtype.ext heq
    · exact absurd hab (classSeq_strictAnti K hgt (hall a.1)).ne
  have hcard_le : #(Set.Iio κ) ≤ Cardinal.lift.{u + 1} #(ArchClassGroup K) :=
    Cardinal.mk_le_of_injective (f := fun β : Set.Iio κ ↦ ULift.up (classSeq K β.1 x))
      (fun a b h ↦ hinj (ULift.up.inj h))
  rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord] at hcard_le
  exact (Order.lt_succ _).not_ge (Cardinal.lift_le.mp hcard_le)

/-- Least ordinal $\alpha$ at which the decomposition of $x$ terminates ($x_\alpha = 0$). -/
noncomputable def decompositionLength (x : K) : Ordinal.{u} :=
  sInf {α : Ordinal.{u} | remSeq K α x = 0}

theorem remSeq_decompositionLength (x : K) :
    remSeq K (decompositionLength K x) x = 0 := by
  have hne : Set.Nonempty {α : Ordinal.{u} | remSeq K α x = 0} := exists_remSeq_eq_zero K x
  exact csInf_mem hne

theorem remSeq_ne_zero_of_lt_decompositionLength {x : K} {β : Ordinal.{u}}
    (hβ : β < decompositionLength K x) :
    remSeq K β x ≠ 0 := by
  intro h0
  exact hβ.not_ge (csInf_le' h0)

/-- The spectrum $\mathrm{spec}(x) \subset \Lambda$ (`main.tex:416`). -/
noncomputable def spectrumSet (x : K) : Set (ArchClassGroup K) :=
  Set.range (fun β : Set.Iio (decompositionLength K x) ↦ classSeq K β.1 x)

/-- The spectral coefficient function $f_x : \Lambda \to \mathbb{R}$ from equation `(3.4)`
(`main.tex:451`). -/
noncomputable def spectralCoeff (x : K) (l : ArchClassGroup K) : ℝ := by
  classical
  exact if h : ∃ β < decompositionLength K x, classSeq K β x = l then
    coeffSeq K (Classical.choose h) x
  else 0

theorem spectralCoeff_apply_of_lt {x : K} {β : Ordinal.{u}} (hβ : β < decompositionLength K x) :
    spectralCoeff K x (classSeq K β x) = coeffSeq K β x := by
  classical
  have hex : ∃ γ < decompositionLength K x, classSeq K γ x = classSeq K β x := ⟨β, hβ, rfl⟩
  dsimp [spectralCoeff]
  rw [dite_eq_left hex]
  have hspec := Classical.choose_spec hex
  have heq_ord : Classical.choose hex = β := by
    rcases lt_trichotomy (Classical.choose hex) β with hlt | heq | hgt
    · exact absurd hspec.2
        (classSeq_strictAnti K hlt (remSeq_ne_zero_of_lt_decompositionLength K hβ)).ne'
    · exact heq
    · exact absurd hspec.2
        (classSeq_strictAnti K hgt (remSeq_ne_zero_of_lt_decompositionLength K hspec.1)).ne
  rw [heq_ord]

theorem spectralCoeff_eq_zero_of_notMem {x : K} {l : ArchClassGroup K}
    (hl : l ∉ spectrumSet K x) :
    spectralCoeff K x l = 0 := by
  classical
  have hnex : ¬ ∃ β < decompositionLength K x, classSeq K β x = l := by
    rintro ⟨β, hβ, rfl⟩; exact hl ⟨⟨β, hβ⟩, rfl⟩
  dsimp [spectralCoeff]
  rw [dite_eq_right hnex]

/-! ### Lemma 3.1 and Theorem 3.1 (`main.tex:418–443`) -/

/-- **Lemma 3.1** (`main.tex:418`): Every nonstandard number $x \in {}^*\mathbb{R}$ is uniquely
characterized by its transfinite sequence $(c_\alpha, \lambda_\alpha)$. -/
theorem decomposition_unique {x y : K}
    (hseq : ∀ α : Ordinal.{u}, classSeq K α x = classSeq K α y ∧ coeffSeq K α x = coeffSeq K α y) :
    x = y := by
  let α := max (decompositionLength K x) (decompositionLength K y)
  have hx0 : remSeq K α x = 0 :=
    remSeq_eq_zero_of_le K (le_max_left _ _) (remSeq_decompositionLength K x)
  have hy0 : remSeq K α y = 0 :=
    remSeq_eq_zero_of_le K (le_max_right _ _) (remSeq_decompositionLength K y)
  have hagree : ∀ β < α,
      remSeq K β x ≠ 0 ∧ remSeq K β y ≠ 0 ∧
      classSeq K β y = classSeq K β x ∧ coeffSeq K β y = coeffSeq K β x := by
    intro β hβ
    rcases lt_max_iff.mp hβ with hβx | hβy
    · have hnx := remSeq_ne_zero_of_lt_decompositionLength K hβx
      have hny : remSeq K β y ≠ 0 := by
        intro h0
        have hbotx : classSeq K β x = ⊥ :=
          (hseq β).1.trans (archClassOf_eq_bot_iff.mpr h0)
        exact hnx (archClassOf_eq_bot_iff.mp hbotx)
      exact ⟨hnx, hny, (hseq β).1.symm, (hseq β).2.symm⟩
    · have hny := remSeq_ne_zero_of_lt_decompositionLength K hβy
      have hnx : remSeq K β x ≠ 0 := by
        intro h0
        have hboty : classSeq K β y = ⊥ :=
          (hseq β).1.symm.trans (archClassOf_eq_bot_iff.mpr h0)
        exact hny (archClassOf_eq_bot_iff.mp hboty)
      exact ⟨hnx, hny, (hseq β).1.symm, (hseq β).2.symm⟩
  have hs_eq : partialSumSeq K α x = partialSumSeq K α y :=
    partialSumSeq_eq_of_agree K hagree
  dsimp [remSeq] at hx0 hy0
  rw [sub_eq_zero.mp hx0, sub_eq_zero.mp hy0, hs_eq]

/-- **Lemma 3.1 (spectral-function form)** (`main.tex:454`): Two elements $x, y \in {}^*\mathbb{R}$
with $f_x(\lambda) = f_y(\lambda)$ for all $\lambda \in \Lambda$ are equal. -/
theorem eq_of_spectralCoeff_eq {x y : K}
    (hf : ∀ l : ArchClassGroup K, spectralCoeff K x l = spectralCoeff K y l) :
    x = y := by
  have hstep_dir : ∀ {u v : K},
      (∀ l : ArchClassGroup K, spectralCoeff K u l = spectralCoeff K v l) →
      ∀ (δ : Ordinal.{u}),
        (∀ ξ < δ,
          (remSeq K ξ u = 0 ↔ remSeq K ξ v = 0) ∧
          (remSeq K ξ u ≠ 0 → classSeq K ξ u = classSeq K ξ v ∧ coeffSeq K ξ u = coeffSeq K ξ v)) →
        remSeq K δ u ≠ 0 →
        remSeq K δ v ≠ 0 ∧ classSeq K δ u = classSeq K δ v ∧ coeffSeq K δ u = coeffSeq K δ v := by
    intro u v huv δ ih hnu
    have hδu : δ < decompositionLength K u := by
      by_contra hnot
      exact hnu (remSeq_eq_zero_of_le K (not_lt.mp hnot) (remSeq_decompositionLength K u))
    have hcu_ne : coeffSeq K δ u ≠ 0 :=
      (step_coeff_ne_zero_and_class_lt (K := K) hnu).1
    have hfv_ne : spectralCoeff K v (classSeq K δ u) ≠ 0 := by
      rw [← huv, spectralCoeff_apply_of_lt K hδu]; exact hcu_ne
    have hmem_v : classSeq K δ u ∈ spectrumSet K v := by
      by_contra hnot; exact hfv_ne (spectralCoeff_eq_zero_of_notMem K hnot)
    obtain ⟨⟨δ', hδ'⟩, hcl'⟩ := hmem_v
    dsimp only at hcl'
    have hδ'_eq : δ' = δ := by
      rcases lt_trichotomy δ' δ with hlt' | heq' | hgt'
      · have h1 := ih δ' hlt'
        have hnv' := remSeq_ne_zero_of_lt_decompositionLength K hδ'
        have hnu' : remSeq K δ' u ≠ 0 := fun h0 ↦ hnv' (h1.1.mp h0)
        have hanti := classSeq_strictAnti K hlt' hnu
        rw [(h1.2 hnu').1, hcl'] at hanti
        exact absurd rfl hanti.ne
      · exact heq'
      · exfalso
        have hnv' := remSeq_ne_zero_of_lt_decompositionLength K hδ'
        have hnv : remSeq K δ v ≠ 0 := fun h0 ↦ hnv' (remSeq_eq_zero_of_le K hgt'.le h0)
        have hcv_ne : coeffSeq K δ v ≠ 0 :=
          (step_coeff_ne_zero_and_class_lt (K := K) hnv).1
        have hδv : δ < decompositionLength K v := hgt'.trans hδ'
        have hfu_ne : spectralCoeff K u (classSeq K δ v) ≠ 0 := by
          rw [huv, spectralCoeff_apply_of_lt K hδv]; exact hcv_ne
        have hmem_u : classSeq K δ v ∈ spectrumSet K u := by
          by_contra hnot; exact hfu_ne (spectralCoeff_eq_zero_of_notMem K hnot)
        obtain ⟨⟨δ'', hδ''⟩, hcl''⟩ := hmem_u
        dsimp only at hcl''
        have hanti_v := classSeq_strictAnti K hgt' hnv'
        rw [hcl', ← hcl''] at hanti_v
        have hδ''_lt : δ'' < δ := by
          rcases lt_trichotomy δ'' δ with hlt'' | heq'' | hgt''
          · exact hlt''
          · subst δ''; exact absurd rfl hanti_v.ne
          · have hnu'' := remSeq_ne_zero_of_lt_decompositionLength K hδ''
            exact absurd hanti_v (classSeq_strictAnti K hgt'' hnu'').asymm
        have h1 := ih δ'' hδ''_lt
        have hnu'' := remSeq_ne_zero_of_lt_decompositionLength K hδ''
        have hcl_eq : classSeq K δ'' v = classSeq K δ'' u := (h1.2 hnu'').1.symm
        have hanti_v2 := classSeq_strictAnti K hδ''_lt hnv
        rw [hcl_eq, hcl''] at hanti_v2
        exact absurd rfl hanti_v2.ne
    subst δ'
    have hnv := remSeq_ne_zero_of_lt_decompositionLength K hδ'
    have hcoeff_eq : coeffSeq K δ u = coeffSeq K δ v := by
      rw [← spectralCoeff_apply_of_lt K hδu, ← spectralCoeff_apply_of_lt K hδ', ← hcl', huv]
    exact ⟨hnv, hcl'.symm, hcoeff_eq⟩
  have hind : ∀ γ : Ordinal.{u}, ∀ β < γ,
      (remSeq K β x = 0 ↔ remSeq K β y = 0) ∧
      (remSeq K β x ≠ 0 → classSeq K β x = classSeq K β y ∧ coeffSeq K β x = coeffSeq K β y) := by
    intro γ
    refine Ordinal.limitRecOn γ ?_ ?_ ?_
    · intro β hβ; exact absurd hβ (not_lt_of_ge bot_le)
    · intro o ih β hβ
      rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hβ) with hlt | rfl
      · exact ih β hlt
      · refine ⟨⟨fun hx0 ↦ ?_, fun hy0 ↦ ?_⟩, fun hnx ↦ ?_⟩
        · by_contra hny
          exact (hstep_dir (fun l ↦ (hf l).symm) β
            (fun ξ hξ ↦ ⟨(ih ξ hξ).1.symm, fun hnyξ ↦ by
              have hnxξ : remSeq K ξ x ≠ 0 := fun h0 ↦ hnyξ ((ih ξ hξ).1.mp h0)
              exact ⟨((ih ξ hξ).2 hnxξ).1.symm, ((ih ξ hξ).2 hnxξ).2.symm⟩⟩) hny).1 hx0
        · by_contra hnx
          exact (hstep_dir hf β ih hnx).1 hy0
        · exact (hstep_dir hf β ih hnx).2
    · intro δ _ ih β hβ
      exact ih (β + 1) (Order.IsSuccLimit.add_one_lt ‹_› hβ) β (lt_add_of_pos_right β zero_lt_one)
  apply decomposition_unique K
  intro α
  have hα := hind (α + 1) α (lt_add_of_pos_right α zero_lt_one)
  rcases eq_or_ne (remSeq K α x) 0 with hx0 | hnx
  · have hy0 : remSeq K α y = 0 := hα.1.mp hx0
    have hcl : classSeq K α x = classSeq K α y := by
      dsimp [classSeq]; rw [hx0, hy0]
    have hcf : coeffSeq K α x = coeffSeq K α y := by
      dsimp [coeffSeq]; rw [hx0, hy0, hcl]
    exact ⟨hcl, hcf⟩
  · exact hα.2 hnx

/-- Every ordinal $\xi$ decomposes uniquely as $\beta + n$ where $\beta \le \xi$ is either $0$ or
a limit ordinal, and $n \in \mathbb{N}$. -/
theorem exists_limit_add_nat (ξ : Ordinal.{u}) :
    ∃ (β : Ordinal.{u}) (n : ℕ), (β = 0 ∨ Order.IsSuccLimit β) ∧ ξ = β + n := by
  induction ξ using Ordinal.limitRecOn with
  | zero => exact ⟨0, 0, Or.inl rfl, by simp⟩
  | add_one γ ih =>
    obtain ⟨β, n, hβ, rfl⟩ := ih
    refine ⟨β, n + 1, hβ, ?_⟩
    rw [Nat.cast_add, Nat.cast_one, add_assoc]
  | limit γ hlim _ =>
    exact ⟨γ, 0, Or.inr hlim, by simp⟩

/-- **Theorem 3.1** (`main.tex:434`): For every $x \in {}^*\mathbb{R}$, the cardinality of its
spectrum satisfies $|\mathrm{spec}(x)| < |{}^*\mathbb{R}|$. -/
theorem card_spectrumSet_lt (x : K) : #(spectrumSet K x) < #K := by
  classical
  let α : Ordinal.{u} := decompositionLength K x
  let L := {β : Set.Iio α | Order.IsSuccLimit β.1}
  have hlim_emb : ∀ β : L,
      hirshfeldOrd K (partialSumSeq K β.1.1 x) < hirshfeldOrd K x := by
    intro β
    have hnonterm : ∀ ξ < β.1.1, remSeq K ξ x ≠ 0 :=
      fun ξ hξ ↦ remSeq_ne_zero_of_lt_decompositionLength K (hξ.trans β.1.2)
    have hnex : ¬ ∃ (ξ : Ordinal.{u}) (_ : ξ < β.1.1), remSeq K ξ x = 0 := by
      rintro ⟨ξ, hξ, h0⟩; exact hnonterm ξ hξ h0
    let Sβ : Set K := {y : K | agreeBefore K β.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x y}
    have hxSβ : x ∈ Sβ := agreeBefore_self K β.1.1 (fun ξ _ ↦ partialSumSeq K ξ) hnonterm
    have hSβ : Sβ.Nonempty := ⟨x, hxSβ⟩
    have hlim_eq : partialSumSeq K β.1.1 x = hirshfeldMin Sβ hSβ := by
      rw [partialSumSeq_limit K β.2, dite_eq_right hnex]
    have hne : x ≠ partialSumSeq K β.1.1 x := by
      intro heq
      have h0 : remSeq K β.1.1 x = 0 := by dsimp [remSeq]; rw [← heq, _root_.sub_self]
      exact remSeq_ne_zero_of_lt_decompositionLength K β.1.2 h0
    rw [hlim_eq]
    exact hirshfeldMin_lt hSβ hxSβ (by rwa [← hlim_eq])
  have hlim_inj : Function.Injective
      (fun β : L ↦ (⟨hirshfeldOrd K (partialSumSeq K β.1.1 x), hlim_emb β⟩ :
        Set.Iio (hirshfeldOrd K x))) := by
    intro β₁ β₂ heq
    have hord_eq : hirshfeldOrd K (partialSumSeq K β₁.1.1 x) =
        hirshfeldOrd K (partialSumSeq K β₂.1.1 x) := congrArg Subtype.val heq
    have hs_eq : partialSumSeq K β₁.1.1 x = partialSumSeq K β₂.1.1 x :=
      hirshfeldOrd_injective K hord_eq
    rcases lt_trichotomy β₁.1.1 β₂.1.1 with hlt | heq' | hgt
    · exfalso
      have hnonterm2 : ∀ ξ < β₂.1.1, remSeq K ξ x ≠ 0 :=
        fun ξ hξ ↦ remSeq_ne_zero_of_lt_decompositionLength K (hξ.trans β₂.1.2)
      have hnex2 : ¬ ∃ (ξ : Ordinal.{u}) (_ : ξ < β₂.1.1), remSeq K ξ x = 0 := by
        rintro ⟨ξ, hξ, h0⟩; exact hnonterm2 ξ hξ h0
      have hlim_eq2 : partialSumSeq K β₂.1.1 x =
          hirshfeldMin {y : K | agreeBefore K β₂.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x y}
            ⟨x, agreeBefore_self K β₂.1.1 (fun ξ _ ↦ partialSumSeq K ξ) hnonterm2⟩ := by
        rw [partialSumSeq_limit K β₂.2, dite_eq_right hnex2]
      have hm2 : agreeBefore K β₂.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x
          (partialSumSeq K β₂.1.1 x) := by
        have hm := hirshfeldMin_mem
          {y : K | agreeBefore K β₂.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x y}
          ⟨x, agreeBefore_self K β₂.1.1 (fun ξ _ ↦ partialSumSeq K ξ) hnonterm2⟩
        rw [← hlim_eq2] at hm
        exact Set.mem_ofPred_eq.mp hm
      have hagree1 : ∀ ξ < β₁.1.1,
          remSeq K ξ x ≠ 0 ∧ remSeq K ξ (partialSumSeq K β₂.1.1 x) ≠ 0 ∧
          classSeq K ξ (partialSumSeq K β₂.1.1 x) = classSeq K ξ x ∧
          coeffSeq K ξ (partialSumSeq K β₂.1.1 x) = coeffSeq K ξ x :=
        fun ξ hξ ↦ hm2 ξ (hξ.trans hlt)
      have hβ1_eq := partialSumSeq_eq_of_agree K hagree1
      have hrem_zero : remSeq K β₁.1.1 (partialSumSeq K β₂.1.1 x) = 0 := by
        dsimp [remSeq]; rw [← hβ1_eq, hs_eq, _root_.sub_self]
      exact (hm2 β₁.1.1 hlt).2.1 hrem_zero
    · exact Subtype.ext (Subtype.ext heq')
    · exfalso
      have hnonterm1 : ∀ ξ < β₁.1.1, remSeq K ξ x ≠ 0 :=
        fun ξ hξ ↦ remSeq_ne_zero_of_lt_decompositionLength K (hξ.trans β₁.1.2)
      have hnex1 : ¬ ∃ (ξ : Ordinal.{u}) (_ : ξ < β₁.1.1), remSeq K ξ x = 0 := by
        rintro ⟨ξ, hξ, h0⟩; exact hnonterm1 ξ hξ h0
      have hlim_eq1 : partialSumSeq K β₁.1.1 x =
          hirshfeldMin {y : K | agreeBefore K β₁.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x y}
            ⟨x, agreeBefore_self K β₁.1.1 (fun ξ _ ↦ partialSumSeq K ξ) hnonterm1⟩ := by
        rw [partialSumSeq_limit K β₁.2, dite_eq_right hnex1]
      have hm1 : agreeBefore K β₁.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x
          (partialSumSeq K β₁.1.1 x) := by
        have hm := hirshfeldMin_mem
          {y : K | agreeBefore K β₁.1.1 (fun ξ _ ↦ partialSumSeq K ξ) x y}
          ⟨x, agreeBefore_self K β₁.1.1 (fun ξ _ ↦ partialSumSeq K ξ) hnonterm1⟩
        rw [← hlim_eq1] at hm
        exact Set.mem_ofPred_eq.mp hm
      have hagree2 : ∀ ξ < β₂.1.1,
          remSeq K ξ x ≠ 0 ∧ remSeq K ξ (partialSumSeq K β₁.1.1 x) ≠ 0 ∧
          classSeq K ξ (partialSumSeq K β₁.1.1 x) = classSeq K ξ x ∧
          coeffSeq K ξ (partialSumSeq K β₁.1.1 x) = coeffSeq K ξ x :=
        fun ξ hξ ↦ hm1 ξ (hξ.trans hgt)
      have hβ2_eq := partialSumSeq_eq_of_agree K hagree2
      have hrem_zero : remSeq K β₂.1.1 (partialSumSeq K β₁.1.1 x) = 0 := by
        dsimp [remSeq]; rw [← hβ2_eq, ← hs_eq, _root_.sub_self]
      exact (hm1 β₂.1.1 hgt).2.1 hrem_zero
  have hL_lt : #L < Cardinal.lift.{u + 1, u} #K := by
    have h1 : #L ≤ #(Set.Iio (hirshfeldOrd K x)) := Cardinal.mk_le_of_injective hlim_inj
    rw [Ordinal.cardinalMk_Iio] at h1
    exact h1.trans_lt (Cardinal.lift_lt.mpr (card_hirshfeldOrd_lt K x))
  have hK_uncountable : (ℵ₀ : Cardinal.{u + 1}) < Cardinal.lift.{u + 1, u} #K := by
    have hR_le : Cardinal.lift.{u, 0} #ℝ ≤ #K := by
      have h0 := Cardinal.mk_le_of_injective
        (f := fun r : ULift.{u} ℝ ↦ NonstandardRealExt.toReal r.down)
        (fun _ _ h ↦ ULift.ext ((NonstandardRealExt.toReal (K := K)).injective h))
      simpa [Cardinal.mk_uLift] using h0
    have hK_gt : (ℵ₀ : Cardinal.{u}) < #K := by
      have h1 : (ℵ₀ : Cardinal.{u}) < Cardinal.lift.{u, 0} #ℝ := by
        rw [← Cardinal.lift_aleph0.{u, 0}]
        exact Cardinal.lift_lt.mpr (Cardinal.mk_real ▸ Cardinal.aleph0_lt_continuum)
      exact h1.trans_le hR_le
    rw [← Cardinal.lift_aleph0.{u + 1, u}]
    exact Cardinal.lift_lt.mpr hK_gt
  let decomp : Set.Iio α → Option L × ULift.{u + 1} ℕ := fun ξ ↦
    let h := exists_limit_add_nat ξ.1
    let β := Classical.choose h
    let n := Classical.choose (Classical.choose_spec h)
    have hspec := Classical.choose_spec (Classical.choose_spec h)
    have hle_add : β ≤ β + (n : Ordinal.{u}) := by
      simp
    have hβ_lt : β < α := hle_add.trans_lt (hspec.2 ▸ ξ.2)
    if hlim : Order.IsSuccLimit β then (some ⟨⟨β, hβ_lt⟩, hlim⟩, ULift.up n)
    else (none, ULift.up n)
  have hdecomp_inj : Function.Injective decomp := by
    intro ξ₁ ξ₂ heq
    dsimp [decomp] at heq
    set h₁ := exists_limit_add_nat ξ₁.1
    set h₂ := exists_limit_add_nat ξ₂.1
    have hspec₁ := Classical.choose_spec (Classical.choose_spec h₁)
    have hspec₂ := Classical.choose_spec (Classical.choose_spec h₂)
    split_ifs at heq with hl₁ hl₂ hl₂
    · simp only [Prod.mk.injEq, Option.some.injEq, Subtype.mk.injEq, ULift.up.injEq] at heq
      apply Subtype.ext
      rw [hspec₁.2, hspec₂.2]
      congr 1
      · exact heq.1
      · exact congrArg Nat.cast heq.2
    · simp at heq
    · simp at heq
    · simp only [Prod.mk.injEq, ULift.up.injEq] at heq
      have hβ1_0 : Classical.choose h₁ = 0 := hspec₁.1.resolve_right hl₁
      have hβ2_0 : Classical.choose h₂ = 0 := hspec₂.1.resolve_right hl₂
      apply Subtype.ext
      rw [hspec₁.2, hspec₂.2]
      congr 1
      · rw [hβ1_0, hβ2_0]
      · exact congrArg Nat.cast heq.2
  have hIio_lt : #(Set.Iio α) < Cardinal.lift.{u + 1, u} #K := by
    have h1 : #(Set.Iio α) ≤ #(Option L × ULift.{u + 1} ℕ) :=
      Cardinal.mk_le_of_injective hdecomp_inj
    simp only [Cardinal.mk_prod, Cardinal.mk_option, Cardinal.mk_denumerable,
      Cardinal.lift_id] at h1
    have h1_lt : (1 : Cardinal.{u + 1}) < Cardinal.lift.{u + 1, u} #K :=
      Cardinal.one_lt_aleph0.trans hK_uncountable
    have hopt_lt : #L + 1 < Cardinal.lift.{u + 1, u} #K :=
      Cardinal.add_lt_of_lt hK_uncountable.le hL_lt h1_lt
    exact h1.trans_lt (Cardinal.mul_lt_of_lt hK_uncountable.le hopt_lt hK_uncountable)
  have hrange_le : Cardinal.lift.{u + 1, u} #(spectrumSet K x) ≤ #(Set.Iio α) := by
    have hsurj : Function.Surjective
        (fun β : Set.Iio α ↦
          ULift.up.{u + 1, u} (⟨classSeq K β.1 x, ⟨β, rfl⟩⟩ : spectrumSet K x)) := by
      rintro ⟨⟨l, ⟨β, rfl⟩⟩⟩
      exact ⟨β, rfl⟩
    have h2 := Cardinal.mk_le_of_surjective hsurj
    simpa [Cardinal.mk_uLift] using h2
  exact Cardinal.lift_lt.mp (hrange_le.trans_lt hIio_lt)

/-- Counterexample showing that equation `(3.1)` (`main.tex:384, 387`) cannot place absolute
value bars around $c_i \cdot a_{\lambda_i}$: for $x = -1$, the signed update
$s_1 = s_0 + c_0 \cdot a_{\lambda_0}$ gives $s_1 = -1 = x$, whereas
$s_0 + |c_0 \cdot a_{\lambda_0}| = 1 \ne -1$. -/
theorem eq_3_1_abs_counterexample :
    coeffSeq K 0 (-1 : K) = -1 ∧
    partialSumSeq K 1 (-1 : K) = (-1 : K) ∧
    partialSumSeq K 0 (-1 : K) +
      |NonstandardRealExt.toReal (coeffSeq K 0 (-1 : K)) *
        archRep K (classSeq K 0 (-1 : K))| ≠ (-1 : K) := by
  have hrem0 : remSeq K 0 (-1 : K) = -1 := remSeq_zero K (-1)
  have hcls0 : classSeq K 0 (-1 : K) = archClassOne K := by
    rw [classSeq_def, hrem0, archClassOf_def, archClassOne_def,
      ArchimedeanClass.mk_neg, ArchimedeanClass.mk_one]
  have hrep0 : archRep K (classSeq K 0 (-1 : K)) = 1 := by
    rw [hcls0, archRep_one]
  have hcoeff0 : coeffSeq K 0 (-1 : K) = -1 := by
    rw [coeffSeq_def, hrem0, hrep0, div_one (-1 : K),
      ← map_one (NonstandardRealExt.toReal (K := K)),
      ← map_neg (NonstandardRealExt.toReal (K := K)), NonstandardRealExt.stdPart_toReal]
  have hsum1 : partialSumSeq K 1 (-1 : K) = -1 := by
    rw [← zero_add (1 : Ordinal.{u}), partialSumSeq_add_one]
    split_ifs with h0
    · exfalso; rw [hrem0] at h0; exact neg_ne_zero.mpr one_ne_zero h0
    · rw [partialSumSeq_zero, zero_add, hcoeff0, hrep0, mul_one, map_neg, map_one]
  have habs_ne : partialSumSeq K 0 (-1 : K) +
      |NonstandardRealExt.toReal (coeffSeq K 0 (-1 : K)) *
        archRep K (classSeq K 0 (-1 : K))| ≠ (-1 : K) := by
    rw [partialSumSeq_zero, zero_add, hcoeff0, hrep0, mul_one, map_neg, map_one, abs_neg, abs_one]
    linarith [(zero_lt_one : (0 : K) < 1)]
  exact ⟨hcoeff0, hsum1, habs_ne⟩

end TransfiniteDecomposition

/-! ### Nonstandard Circle `${}^*S^1$` Decomposition (`main.tex:457–463`) -/

section NonstandardCircle

variable (K : Type*) [LinearOrder K] [Field K] [IsOrderedRing K] [NonstandardRealExt K]

/-- Positivity of ${}^*(2\pi)$ in $K$. -/
theorem two_pi_toReal_pos :
    0 < NonstandardRealExt.toReal (K := K) (2 * Real.pi) := by
  rw [← map_zero NonstandardRealExt.toReal]
  exact NonstandardRealExt.toReal.monotone'.strictMono_of_injective
    NonstandardRealExt.toReal.injective Real.two_pi_pos

/-- The nonstandard circle ${}^*S^1 = {}^*[0, 2\pi] / (0 \sim 2\pi)$ (`main.tex:457`), realized
as the fundamental semi-interval ${}^*[0, 2\pi) \subset K$ whose endpoints $0$ and $2\pi$ are
identified by `circleStdPart`. -/
noncomputable abbrev NonstandardCircle :=
  Set.Ico (0 : K) (NonstandardRealExt.toReal (K := K) (2 * Real.pi))

/-- Fundamental-domain coordinate $x \in {}^*[0, 2\pi)$ of $\theta \in {}^*S^1$
(`main.tex:457–461`). -/
def circleLift (θ : NonstandardCircle K) : K :=
  θ.1

/-- Definitional unfolding of `circleLift`. -/
theorem circleLift_def (θ : NonstandardCircle K) : circleLift K θ = θ.1 := rfl

theorem circleLift_mem_Ico (θ : NonstandardCircle K) :
    circleLift K θ ∈ Set.Ico 0 (NonstandardRealExt.toReal (K := K) (2 * Real.pi)) :=
  θ.2

theorem circleLift_finite (θ : NonstandardCircle K) :
    0 ≤ ArchimedeanClass.mk (circleLift K θ) := by
  have hmem := circleLift_mem_Ico K θ
  have h0 : NonstandardRealExt.toReal (K := K) 0 ≤ circleLift K θ := by
    rw [map_zero]; exact hmem.1
  exact ArchimedeanClass.mk_nonneg_of_le_of_le_of_archimedean
    NonstandardRealExt.toReal h0 hmem.2.le

/-- Leading standard-circle coefficient $c_0 \in S^1 = \mathbb{R} / 2\pi\mathbb{Z}$ at $\lambda_0$
(`main.tex:461`), automatically identifying $\mathrm{st}(x) = 0$ and $\mathrm{st}(x) = 2\pi$. -/
noncomputable def circleStdPart (θ : NonstandardCircle K) : AddCircle (2 * Real.pi) :=
  (stdPart (circleLift K θ) : AddCircle (2 * Real.pi))

/-- Infinitesimal angular remainder $x - \mathrm{toReal}(\mathrm{st}(x))$ (`main.tex:461–463`). -/
noncomputable def circleInfinitesimalPart (θ : NonstandardCircle K) : K :=
  circleLift K θ - NonstandardRealExt.toReal (stdPart (circleLift K θ))

/-- Definitional unfolding of `circleInfinitesimalPart`. -/
theorem circleInfinitesimalPart_def (θ : NonstandardCircle K) :
    circleInfinitesimalPart K θ =
      circleLift K θ - NonstandardRealExt.toReal (stdPart (circleLift K θ)) := rfl

theorem circleInfinitesimalPart_infinitesimal (θ : NonstandardCircle K) :
    0 < ArchimedeanClass.mk (circleInfinitesimalPart K θ) :=
  NonstandardRealExt.archimedeanClassMk_sub_toReal_stdPart_pos (circleLift_finite K θ)

/-- Spectral coefficients $f_\theta(\lambda)$ for $\theta \in {}^*S^1$ (`main.tex:463`):
vanishing for $\lambda \ge \lambda_0$ (with $c_0 \in S^1$ stored in `circleStdPart`), and given by
the transfinite decomposition of `circleInfinitesimalPart` for $\lambda < \lambda_0$. -/
noncomputable def circleSpectralCoeff (θ : NonstandardCircle K) (l : ArchClassGroup K) : ℝ :=
  if l < archClassOne K then spectralCoeff K (circleInfinitesimalPart K θ) l else 0

/-- Definitional unfolding of `circleSpectralCoeff`. -/
theorem circleSpectralCoeff_def (θ : NonstandardCircle K) (l : ArchClassGroup K) :
    circleSpectralCoeff K θ l =
      if l < archClassOne K then spectralCoeff K (circleInfinitesimalPart K θ) l else 0 := rfl

theorem circleSpectralCoeff_eq_zero_of_ge {θ : NonstandardCircle K} {l : ArchClassGroup K}
    (hl : archClassOne K ≤ l) :
    circleSpectralCoeff K θ l = 0 := by
  simp [circleSpectralCoeff, not_lt.mpr hl]

end NonstandardCircle

end Papers.arxiv_2604_13089
