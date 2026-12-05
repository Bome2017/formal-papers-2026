module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Romero Schellhorn, Till Mossakowski,
   Björn Gehrke, "NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics
   for Neurosymbolic Learning", arXiv:2606.19279 (v1), https://arxiv.org/abs/2606.19279.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19279.Semantics
public import Papers.arxiv_2606_19279.LogTens
public import PaperLib.Analysis.SpecialFunctions.Softmax

/-!
# The Running Example: MNIST Addition, Discrete Convolution, and the Softmax Bridge

This module formalizes Section 4 (`\label{sec:mnist}`, "The Running Example: MNIST Addition") and
the reference accuracy bounds of Section 6 (`\label{sec:eval}`, "Inference and Evaluation", Table 3
`\label{tab:addition}`) of Daniel Romero Schellhorn, Till Mossakowski, and Björn Gehrke,
*NeSyCat Torch: A Differentiable Tensor Implementation of Categorical Semantics for
Neurosymbolic Learning* (`arXiv:2606.19279v1`).

## Main declarations

- **MNIST addition domain signature, formula, and semantics (`\label{sec:mnist}`, lines 327–345,
  362–363, and 390–395)**:
  - `Papers.arxiv_2606_19279.MnistSort`, `Papers.arxiv_2606_19279.mnistSignature`,
    `Papers.arxiv_2606_19279.mnistInterpretation`,
    `Papers.arxiv_2606_19279.mnistAdditionFormula`,
    `Papers.arxiv_2606_19279.mnistAdditionNesyFormula`: the domain signature $\Sigma$ with sorts
    $\mathsf{Image}, \mathsf{Digit}, \mathsf{Nat}$, Kleisli symbol
    $\mathsf{digit} : \mathsf{Image} \to \mathcal{M}\,\mathsf{Digit}$, two-sided Nesy symbol
    $\mathrm{dig}_\theta : \bigcirc\mathsf{Image} \to \bigcirc\mathsf{Digit}$, Tarski symbols
    $\mathsf{+} : \mathsf{Digit}^2 \to \mathsf{Nat}$ and $\mathsf{=} : \mathsf{Nat}^2 \to \tau$,
    and both the Kleisli and two-sided Nesy MNIST addition $\mathbf{do}$-formulas.
  - `Papers.arxiv_2606_19279.sem_mnistAdditionFormula`,
    `Papers.arxiv_2606_19279.sem_mnistAdditionNesyFormula`,
    `Papers.arxiv_2606_19279.sem_mnistAdditionFormula_dist_true`,
    `Papers.arxiv_2606_19279.sem_mnistAdditionFormula_tens_true`: proof that Definition 4
    (`sem`) unfolds to the monadic $\mathbf{do}$-program and computes the law of total
    probability in $\mathcal{D}$ and discrete convolution in $\mathcal{T}$.
- **Discrete convolution via functorial pushforward of addition (`\label{sec:mnist}`,
  lines 347–360)**:
  - `Papers.arxiv_2606_19279.finSum`, `Papers.arxiv_2606_19279.finConv`,
    `Papers.arxiv_2606_19279.tens_map_finSum_outer`,
    `Papers.arxiv_2606_19279.tens_map_mnistDigitSum_outer`.
- **The $\mathcal{D} \leftrightarrow \mathcal{T}$ softmax bridge, `LogTens`, and deferred
  normalization (`\label{sec:mnist}`, lines 362–446)**:
  - `Papers.arxiv_2606_19279.decSoftmax`, `Papers.arxiv_2606_19279.constTens`,
    `Papers.arxiv_2606_19279.decSoftmax_add_constTens`,
    `Papers.arxiv_2606_19279.digitDistFromTens`,
    `Papers.arxiv_2606_19279.digitDistFromTens_pure`: softmax decoding via
    `Finset.univ.softmax` from `PaperLib.Analysis.SpecialFunctions.Softmax` (built on
    `PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`), shift-invariance, and the bridge diagram
    $\mathrm{dig}_\theta^{\mathcal{D}} = \mathrm{dec} \circ \mathrm{dig}_\theta^{\mathcal{T}}
    \circ \mathrm{enc}$.
  - `Papers.arxiv_2606_19279.logConv`, `Papers.arxiv_2606_19279.sumLogTens`,
    `Papers.arxiv_2606_19279.log_toTens_sumLogTens_eq_logConv`,
    `Papers.arxiv_2606_19279.toTensHom_sem_mnistLogTensQuot`,
    `Papers.arxiv_2606_19279.decSoftmax_logConv_eq_dist_map_finSum_prod`,
    `Papers.arxiv_2606_19279.decSoftmax_logConv_apply_eq_sem_dist`: deferred
    normalization and execution through `LogTensQuot` and `sem`.
- **Multi-digit MNIST addition reference bounds (`\label{sec:eval}`, Table 3)**:
  - `Papers.arxiv_2606_19279.multiDigitRefProb`,
    `Papers.arxiv_2606_19279.multiDigitRefProb_one`,
    `Papers.arxiv_2606_19279.multiDigitRefProb_two`,
    `Papers.arxiv_2606_19279.multiDigitRefProb_two_approx`,
    `Papers.arxiv_2606_19279.multiDigitRefProb_four`,
    `Papers.arxiv_2606_19279.multiDigitRefProb_four_approx`,
    `Papers.arxiv_2606_19279.maxFourDigitSum_eq`,
    `Papers.arxiv_2606_19279.forallFinsetQuant_dist_const`,
    `Papers.arxiv_2606_19279.forallFinsetQuant_dist_le`,
    `Papers.arxiv_2606_19279.forallFinsetQuant_dist_ref_witness`.

## Source correspondence

- `nesy2026-paper.tex`:
  - Section 4 (`\label{sec:mnist}`, lines 324–446): grammar, semantics, convolution, softmax bridge,
    and deferred normalization.
  - Section 6 (`\label{sec:eval}`, Table 3 `\label{tab:addition}`, lines 577 and 581–586):
    $0.99^{2N}$ reference bounds (`N = 1, 2, 4`) and maximum four-digit sum `19,998`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2606_19279

universe v

/-! ### 1. MNIST Addition Domain Signature, Formula, and Semantics (Section 4, lines 327–345) -/

section MnistGrammar

/-- The three domain sorts $\mathsf{Image}, \mathsf{Digit}, \mathsf{Nat}$ of the MNIST addition
signature $\Sigma$ (Section 4, line 330). -/
inductive MnistSort : Type where
  /-- Sort $\mathsf{Image}$ of handwritten digit images. -/
  | image : MnistSort
  /-- Sort $\mathsf{Digit}$ of single digits $\{0, \dots, 9\}$. -/
  | digit : MnistSort
  /-- Sort $\mathsf{Nat}$ of natural numbers / digit sums. -/
  | nat : MnistSort
  deriving DecidableEq, Repr

/-- Tarski function symbols of the MNIST addition signature: binary addition
$\mathsf{+} : \mathsf{Digit}^2 \to \mathsf{Nat}$ (Section 4, line 332). -/
inductive MnistFunTarski : List MnistSort → MnistSort → Type where
  /-- Binary digit addition $\mathsf{+} : \mathsf{Digit}, \mathsf{Digit} \to \mathsf{Nat}$. -/
  | add : MnistFunTarski [.digit, .digit] .nat
  deriving DecidableEq, Repr

/-- Kleisli function symbols of the MNIST addition signature: single-digit classifier
$\mathsf{digit} : \mathsf{Image} \to \bigcirc\mathsf{Digit}$ (Section 4, line 331). -/
inductive MnistFunKleisli : List MnistSort → MnistSort → Type where
  /-- Single-digit neural classifier
  $\mathsf{digit} : \mathsf{Image} \to \bigcirc\mathsf{Digit}$. -/
  | digit : MnistFunKleisli [.image] .digit
  deriving DecidableEq, Repr

/-- Two-sided Nesy function symbols of the MNIST addition signature:
$\mathrm{dig}_\theta : \bigcirc\mathsf{Image} \to \bigcirc\mathsf{Digit}$ (Section 4,
lines 362–363). -/
inductive MnistFunNesy : List MnistSort → MnistSort → Type where
  /-- Two-sided neural digit classifier
  $\mathrm{dig}_\theta : \bigcirc\mathsf{Image} \to \bigcirc\mathsf{Digit}$. -/
  | digitNesy : MnistFunNesy [.image] .digit
  deriving DecidableEq, Repr

/-- Tarski relation symbols of the MNIST addition signature: equality on $\mathsf{Nat}$,
$\mathsf{=} : \mathsf{Nat}^2 \to \tau$ (Section 4, line 332). -/
inductive MnistRelTarski : List MnistSort → Type where
  /-- Equality relation $\mathsf{=} : \mathsf{Nat}, \mathsf{Nat} \to \tau$. -/
  | eqNat : MnistRelTarski [.nat, .nat]
  deriving DecidableEq, Repr

/-- The MNIST addition domain signature $\Sigma$ (Section 4, lines 330–333). -/
abbrev mnistSignature : DomainSignature :=
  { Dom := MnistSort
    Quan := PEmpty
    FunTarski := MnistFunTarski
    FunKleisli := MnistFunKleisli
    FunNesy := MnistFunNesy
    RelTarski := MnistRelTarski
    RelKleisli := fun _ ↦ PEmpty
    RelNesy := fun _ ↦ PEmpty }

/-- Domain interpretation $\mathcal{I}_\theta$ of `mnistSignature` over any universe-polymorphic
monad $\mathcal{M} : \mathrm{Type} \to \mathrm{Type}\,v$, given an image carrier `Image`, Kleisli
classifier `dig : Image → M (Fin 10)`, and two-sided Nesy classifier
`digNesy : M Image → M (Fin 10)` (Section 4, lines 330–340 and 362–369). -/
@[expose] def mnistInterpretation {M : Type → Type v} [Monad M] (Image : Type)
    (dig : Image → M (Fin 10))
    (digNesy : M Image → M (Fin 10) := fun mx ↦ mx >>= dig) :
    DomainInterpretation mnistSignature M where
  dom
    | .image => Image
    | .digit => Fin 10
    | .nat => ℕ
  funTarski
    | .add, .cons d₁ (.cons d₂ .nil) => d₁.1 + d₂.1
  funKleisli
    | .digit, .cons x .nil => dig x
  funNesy
    | .digitNesy, .cons mx .nil => digNesy mx
  relTarski
    | .eqNat, .cons n₁ (.cons n₂ .nil) => decide (n₁ = n₂)
  relKleisli R := PEmpty.elim R
  relNesy R := PEmpty.elim R
  quan Q := PEmpty.elim Q

/-- Context $\Gamma_{\mathrm{MNIST}} = [x : \mathsf{Image},\, y : \mathsf{Image},\,
n : \mathsf{Nat}]$ for the MNIST addition axiom (Section 4, lines 329–339). -/
abbrev mnistCtx : List (TarskiType mnistSignature.Dom) :=
  [.dom .image, .dom .image, .dom .nat]

/-- The MNIST addition monadic formula using the Kleisli symbol $\mathsf{digit}$ in the grammar of
Section 3.2 (Section 4, lines 336–339):
$\mathbf{do}\{d_1 \leftarrow \mathrm{dig}_\theta(x);\, d_2 \leftarrow \mathrm{dig}_\theta(y);\,
\mathbf{return}(n = (d_1 + d_2))\}$. -/
@[expose] def mnistAdditionFormula : MonadicFormula mnistSignature mnistCtx :=
  Term.doTwo
    (.appFunKleisli MnistFunKleisli.digit (.cons (.var .here) .nil))
    (.appFunKleisli MnistFunKleisli.digit (.cons (.var (.there .here)) .nil))
    (.ret
      (.appRelTarski MnistRelTarski.eqNat
        (.cons (.var (.there (.there (.there (.there .here)))))
          (.cons
            (.appFunTarski MnistFunTarski.add
              (.cons (.var .here) (.cons (.var (.there .here)) .nil)))
            .nil))))

/-- Two-sided Nesy variant of the MNIST addition formula wiring `MnistFunNesy.digitNesy` on
monadic image arguments $\mathbf{return}\,x$ and $\mathbf{return}\,y$ (Section 4, lines 362–363
and code box lines 389–395). -/
@[expose] def mnistAdditionNesyFormula : MonadicFormula mnistSignature mnistCtx :=
  Term.doTwo
    (.appFunNesy MnistFunNesy.digitNesy (.cons (.ret (.var .here)) .nil))
    (.appFunNesy MnistFunNesy.digitNesy (.cons (.ret (.var (.there .here))) .nil))
    (.ret
      (.appRelTarski MnistRelTarski.eqNat
        (.cons (.var (.there (.there (.there (.there .here)))))
          (.cons
            (.appFunTarski MnistFunTarski.add
              (.cons (.var .here) (.cons (.var (.there .here)) .nil)))
            .nil))))

/-- Evaluating Definition 4 (`sem`) on `mnistAdditionFormula` at valuation `(x, y, n)` yields the
exact monadic $\mathbf{do}$-program
$\mathbf{do}\{d_1 \leftarrow \mathrm{dig}_\theta(x);\, d_2 \leftarrow \mathrm{dig}_\theta(y);\,
\mathbf{return}(n = (d_1 + d_2))\}$ (Section 4, lines 336–345). -/
@[simp, grind =]
theorem sem_mnistAdditionFormula {M : Type → Type v} [Monad M] {Image : Type}
    (dig : Image → M (Fin 10)) (digNesy : M Image → M (Fin 10))
    (x y : Image) (n : ℕ) :
    sem (mnistInterpretation Image dig digNesy) mnistAdditionFormula
        (.cons x (.cons y (.cons n .nil))) =
      (dig x >>= fun d₁ ↦ dig y >>= fun d₂ ↦ pure (decide (n = d₁.1 + d₂.1))) := by
  rw [mnistAdditionFormula, sem_doTwo]
  simp only [sem_appFunKleisli, sem_ret, sem_appRelTarski, sem_appFunTarski,
    semTarskiList_cons, semTarskiList_nil, sem_var]
  dsimp only [mnistInterpretation]
  simp only [Var.lookup_here, Var.lookup_there]

/-- Evaluating Definition 4 (`sem`) on `mnistAdditionNesyFormula` at `(x, y, n)` applies the
two-sided neural classifier `digNesy` to `pure x` and `pure y` (Section 4, lines 362–369 and
389–395). -/
@[simp, grind =]
theorem sem_mnistAdditionNesyFormula {M : Type → Type v} [Monad M] {Image : Type}
    (dig : Image → M (Fin 10)) (digNesy : M Image → M (Fin 10))
    (x y : Image) (n : ℕ) :
    sem (mnistInterpretation Image dig digNesy) mnistAdditionNesyFormula
        (.cons x (.cons y (.cons n .nil))) =
      (digNesy (pure x) >>= fun d₁ ↦ digNesy (pure y) >>= fun d₂ ↦
        pure (decide (n = d₁.1 + d₂.1))) := by
  rw [mnistAdditionNesyFormula, sem_doTwo]
  simp only [sem_appFunNesy, semMonadicList_cons, semMonadicList_nil, sem_ret,
    sem_appRelTarski, sem_appFunTarski, semTarskiList_cons, semTarskiList_nil, sem_var]
  dsimp only [mnistInterpretation]
  simp only [Var.lookup_here, Var.lookup_there]

/-- When `digNesy mx = mx >>= dig` in a lawful monad $\mathcal{M}$, the two-sided Nesy formula
`mnistAdditionNesyFormula` has identical semantics to `mnistAdditionFormula`. -/
theorem sem_mnistAdditionNesyFormula_eq {M : Type → Type v} [Monad M] [LawfulMonad M]
    {Image : Type} (dig : Image → M (Fin 10)) (x y : Image) (n : ℕ) :
    sem (mnistInterpretation Image dig) mnistAdditionNesyFormula
        (.cons x (.cons y (.cons n .nil))) =
      sem (mnistInterpretation Image dig) mnistAdditionFormula
        (.cons x (.cons y (.cons n .nil))) := by
  rw [sem_mnistAdditionNesyFormula, sem_mnistAdditionFormula]
  simp only [mnistInterpretation, pure_bind]

/-- In the probability layer $\mathcal{D}$ (`Dist`), the truth probability assigned to `true` by
`mnistAdditionFormula` at $(x, y, n)$ is the law of total probability over all pairs of digits
$(d_1, d_2) \in \{0,\dots,9\}^2$ summing to $n$ (Section 4, lines 341–345). -/
theorem sem_mnistAdditionFormula_dist_true {Image : Type}
    (dig : Image → Dist (Fin 10)) (digNesy : Dist Image → Dist (Fin 10))
    (x y : Image) (n : ℕ) :
    sem (mnistInterpretation Image dig digNesy) mnistAdditionFormula
        (.cons x (.cons y (.cons n .nil))) true =
      ∑ d₁ : Fin 10, ∑ d₂ : Fin 10,
        if n = d₁.1 + d₂.1 then dig x d₁ * dig y d₂ else 0 := by
  rw [sem_mnistAdditionFormula]
  change Dist.bind (dig x) (fun d₁ ↦ Dist.bind (dig y) (fun d₂ ↦
    Dist.pure (decide (n = d₁.1 + d₂.1)))) true = _
  rw [Dist.bind_apply_fintype]
  refine Finset.sum_congr rfl (fun d₁ _ ↦ ?_)
  rw [Dist.bind_apply_fintype, mul_comm _ (dig x d₁), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d₂ _ ↦ ?_)
  rw [Dist.pure_apply]
  by_cases h : n = d₁.1 + d₂.1 <;> simp [h]

/-- In the tensor layer $\mathcal{T}$ (`Tens`), the weight assigned to `true` by
`mnistAdditionFormula` at $(x, y, n)$ is the discrete convolution sum
$\sum_{d_1 + d_2 = n} \mathrm{dig}_\theta(x)(d_1)\,\mathrm{dig}_\theta(y)(d_2)$ (Section 4,
lines 341–360). -/
theorem sem_mnistAdditionFormula_tens_true {Image : Type}
    (dig : Image → Tens (Fin 10)) (digNesy : Tens Image → Tens (Fin 10))
    (x y : Image) (n : ℕ) :
    sem (mnistInterpretation Image dig digNesy) mnistAdditionFormula
        (.cons x (.cons y (.cons n .nil))) true =
      ∑ d₁ : Fin 10, ∑ d₂ : Fin 10,
        if n = d₁.1 + d₂.1 then dig x d₁ * dig y d₂ else 0 := by
  rw [sem_mnistAdditionFormula]
  change Tens.bind (dig x) (fun d₁ ↦ Tens.bind (dig y) (fun d₂ ↦
    Tens.pure (decide (n = d₁.1 + d₂.1)))) true = _
  rw [Tens.bind_apply_fintype]
  refine Finset.sum_congr rfl (fun d₁ _ ↦ ?_)
  rw [Tens.bind_apply_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d₂ _ ↦ ?_)
  rw [Tens.pure_apply]
  by_cases h : n = d₁.1 + d₂.1 <;> simp [h]

end MnistGrammar

/-! ### 2. Discrete Convolution via Functorial Pushforward of Addition (Section 4, lines 347–360) -/

section DiscreteConvolution

/-- Ordinary bounded addition $\mathsf{sum} : \underline{n} \times \underline{m} \to
\underline{n+m-1}$ on finite index sets $\underline{k} = \{0, \dots, k-1\} = \mathrm{Fin}\,k$ for
$n, m \ge 1$ (Section 4, line 348). -/
@[expose] def finSum {n m : ℕ} [NeZero n] [NeZero m] (p : Fin n × Fin m) : Fin (n + m - 1) :=
  ⟨p.1.1 + p.2.1, by
    have hn : 0 < n := Nat.pos_of_neZero n
    have hm : 0 < m := Nat.pos_of_neZero m
    have h1 : p.1.1 < n := p.1.2
    have h2 : p.2.1 < m := p.2.2
    omega⟩

@[simp, grind =]
lemma finSum_val {n m : ℕ} [NeZero n] [NeZero m] (p : Fin n × Fin m) :
    (finSum p).1 = p.1.1 + p.2.1 := (rfl)

/-- The discrete convolution $(a * b)(s) = \sum_{i + k = s} a_i\,b_k$ of two finite-support weight
vectors $a \in \mathcal{T}(\underline{n})$ and $b \in \mathcal{T}(\underline{m})$ at sum index
$s \in \underline{n+m-1}$ (Section 4, line 357). -/
noncomputable def finConv {n m : ℕ}
    (a : Tens (Fin n)) (b : Tens (Fin m)) (s : Fin (n + m - 1)) : ℝ :=
  ∑ p : Fin n × Fin m with p.1.1 + p.2.1 = s.1, a p.1 * b p.2

@[simp, grind =]
lemma finConv_apply {n m : ℕ}
    (a : Tens (Fin n)) (b : Tens (Fin m)) (s : Fin (n + m - 1)) :
    finConv a b s = ∑ p : Fin n × Fin m with p.1.1 + p.2.1 = s.1, a p.1 * b p.2 := (rfl)

/-- The functorial lift $\mathcal{T}(\mathsf{sum}) : \mathcal{T}(\underline{n} \times \underline{m})
\to \mathcal{T}(\underline{n+m-1})$ applied to the outer product $a \otimes b$ equals the discrete
convolution $(a * b)(s) = \sum_{i+k=s} a_i\,b_k$ (Section 4, Equation line 357). -/
theorem tens_map_finSum_outer {n m : ℕ} [NeZero n] [NeZero m]
    (a : Tens (Fin n)) (b : Tens (Fin m)) (s : Fin (n + m - 1)) :
    Tens.map finSum (Tens.outer a b) s = finConv a b s := by
  rw [Tens.map_apply_fintype, finConv_apply]
  refine Finset.sum_congr ?_ (fun p _ ↦ Tens.outer_apply a b p)
  ext p
  simp [Fin.ext_iff]

/-- Single-digit MNIST specialization ($n = m = 10$, $n + m - 1 = 19$, $s \in \{0, \dots, 18\}$) of
the discrete convolution identity $\mathcal{T}(\mathsf{sum})(a \otimes b)(s) =
\sum_{i+k=s} a_i\,b_k = (a * b)(s)$ (Section 4, Equation line 357). -/
theorem tens_map_mnistDigitSum_outer
    (a b : Tens (Fin 10)) (s : Fin 19) :
    Tens.map (finSum (n := 10) (m := 10)) (Tens.outer a b) s =
      ∑ p : Fin 10 × Fin 10 with p.1.1 + p.2.1 = s.1, a p.1 * b p.2 :=
  tens_map_finSum_outer a b s

end DiscreteConvolution

/-! ### 3. The $\mathcal{D} \leftrightarrow \mathcal{T}$ Softmax Bridge, `LogTens`, and Deferred
Normalization (Section 4, lines 362–446) -/

section SoftmaxBridge

variable {D : Type} [Fintype D]

/-- The softmax decoding map $\mathrm{dec} = \mathrm{softmax} : \mathcal{T}(D) \to \mathcal{D}(D)$
sending a logit weight tensor $z \in \mathcal{T}(D)$ to a probability distribution in
$\mathcal{D}(D)$ via `Finset.univ.softmax` (Section 4, lines 368–377). -/
noncomputable def decSoftmax [Nonempty D] (z : Tens D) : Dist D :=
  ⟨Finsupp.equivFunOnFinite.symm ((Finset.univ : Finset D).softmax z), by
    have hprob : ProbabilityTheory.IsProbDist ((Finset.univ : Finset D).softmax z) :=
      Finset.isProbDist_softmax (ι := D) z
    rw [Finsupp.isProbMeasure_iff]
    refine ⟨hprob.1, ?_⟩
    rw [Finsupp.mass_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact hprob.2⟩

@[simp, grind =]
lemma decSoftmax_apply [Nonempty D] (z : Tens D) (d : D) :
    decSoftmax z d = (Finset.univ : Finset D).softmax z d := (rfl)

/-- Constant vector $c\,\mathbf{1} \in \mathcal{T}(D)$ on a finite domain $D$. -/
noncomputable def constTens (c : ℝ) : Tens D :=
  Tens.ofFun (fun _ ↦ c)

@[simp, grind =]
lemma constTens_apply (c : ℝ) (d : D) : (constTens c : Tens D) d = c :=
  Tens.ofFun_apply (fun _ ↦ c) d

/-- Shift-invariance of the decoding map $\mathrm{dec} = \mathrm{softmax} : \mathcal{T}(D) \to
\mathcal{D}(D)$: $\mathrm{dec}(z + c\,\mathbf{1}) = \mathrm{dec}(z)$ (Section 4, line 444). -/
@[simp]
theorem decSoftmax_add_constTens [Nonempty D] (z : Tens D) (c : ℝ) :
    decSoftmax (z + constTens c) = decSoftmax z := by
  ext d
  simp only [decSoftmax_apply]
  have hfn : ((z + constTens c : Tens D) : D → ℝ) = fun d' ↦ z d' + c := by
    funext d'
    simp
  rw [hfn]
  exact congrFun (Finset.softmax_add_const (Finset.univ : Finset D) (fun d' ↦ z d') c) d

/-- The probability-layer reading $\mathrm{dig}_\theta^{\mathcal{D}} : \mathcal{D}(X) \to
\mathcal{D}(D)$ of a two-sided tensor-layer neural network $\mathrm{dig}_\theta^{\mathcal{T}} :
\mathcal{T}(X) \to \mathcal{T}(D)$, defined as the bridge composition
$\mathrm{dig}_\theta^{\mathcal{D}} = \mathrm{dec} \circ \mathrm{dig}_\theta^{\mathcal{T}} \circ
\mathrm{enc}$ (Section 4, lines 368–377 and code box line 418). -/
noncomputable def digitDistFromTens {X : Type} [Nonempty D]
    (digTens : Tens X → Tens D) (ρ : Dist X) : Dist D :=
  decSoftmax (digTens (encDist ρ))

@[grind =]
lemma digitDistFromTens_def {X : Type} [Nonempty D]
    (digTens : Tens X → Tens D) (ρ : Dist X) :
    digitDistFromTens digTens ρ = decSoftmax (digTens (encDist ρ)) := (rfl)

/-- Commutative diagram identity for a single observed image $x \in X$ entered as a point mass
(delta distribution $\delta_x = \mathrm{Dist.pure}\,x$): encoding sends $\delta_x$ to the one-hot
tensor $e_x = \mathrm{Tens.pure}\,x$, the neural network maps $e_x$ to raw logits
$\mathrm{dig}_\theta^{\mathcal{T}}(e_x)$, and softmax decodes them to $\mathcal{D}(D)$
(Section 4, lines 363–377). -/
@[simp]
theorem digitDistFromTens_pure {X : Type} [Nonempty D]
    (digTens : Tens X → Tens D) (x : X) :
    digitDistFromTens digTens (Dist.pure x) = decSoftmax (digTens (Tens.pure x)) := by
  rw [digitDistFromTens_def, encDist_pure]

/-- Log-space discrete convolution of two digit logit vectors $z_x : \underline{n} \to \mathbb{R}$
and $z_y : \underline{m} \to \mathbb{R}$ over the log-semiring $(\mathbb{R}, \mathrm{logsumexp}, +)$
at sum index $s \in \underline{n+m-1}$ (Section 4, lines 343 and 439–445). -/
noncomputable def logConv {n m : ℕ} [NeZero n] [NeZero m]
    (z₁ : Fin n → ℝ) (z₂ : Fin m → ℝ) (s : Fin (n + m - 1)) : ℝ :=
  ({p : Fin n × Fin m | finSum p = s} : Finset (Fin n × Fin m)).logSumExp
    (fun p ↦ z₁ p.1 + z₂ p.2)

lemma logConv_def {n m : ℕ} [NeZero n] [NeZero m]
    (z₁ : Fin n → ℝ) (z₂ : Fin m → ℝ) (s : Fin (n + m - 1)) :
    logConv z₁ z₂ s =
      ({p : Fin n × Fin m | finSum p = s} : Finset (Fin n × Fin m)).logSumExp
        (fun p ↦ z₁ p.1 + z₂ p.2) := (rfl)

/-- Every sum index $s \in \underline{n+m-1}$ has a nonempty fiber
$\{(i, k) \in \underline{n} \times \underline{m} \mid i + k = s\}$. -/
lemma fiber_finSum_nonempty {n m : ℕ} [NeZero n] [NeZero m] (s : Fin (n + m - 1)) :
    ({p : Fin n × Fin m | finSum p = s} : Finset (Fin n × Fin m)).Nonempty := by
  have hn : 0 < n := Nat.pos_of_neZero n
  have hm : 0 < m := Nat.pos_of_neZero m
  by_cases hs : s.1 < n
  · refine ⟨(⟨s.1, hs⟩, ⟨0, hm⟩), ?_⟩
    simp [Fin.ext_iff]
  · push Not at hs
    refine ⟨(⟨n - 1, by omega⟩, ⟨s.1 - (n - 1), by omega⟩), ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, finSum_val]
    omega

/-- Exponential of `logConv` recovers the discrete convolution of the exponentiated logit vectors:
$\exp(\mathrm{logConv}(z_1, z_2)(s)) = \sum_{i+k=s} \exp(z_1(i))\,\exp(z_2(k))$. -/
theorem exp_logConv {n m : ℕ} [NeZero n] [NeZero m]
    (z₁ : Fin n → ℝ) (z₂ : Fin m → ℝ) (s : Fin (n + m - 1)) :
    Real.exp (logConv z₁ z₂ s) =
      ∑ p : Fin n × Fin m with finSum p = s, Real.exp (z₁ p.1) * Real.exp (z₂ p.2) := by
  rw [logConv_def, Finset.exp_logSumExp (fiber_finSum_nonempty s)]
  exact Finset.sum_congr rfl (fun p _ ↦ Real.exp_add (z₁ p.1) (z₂ p.2))

/-- Sum of two independent digit logit leaves bound inside the quotient log-tensor monad
`LogTensQuot` (Section 4, lines 411–445). -/
noncomputable def sumLogTens {n m : ℕ} [NeZero n] [NeZero m]
    (z₁ : Fin n → ℝ) (z₂ : Fin m → ℝ) : LogTensQuot (Fin (n + m - 1)) :=
  LogTensQuot.ofFinFun z₁ >>= fun d₁ ↦
    LogTensQuot.ofFinFun z₂ >>= fun d₂ ↦
      pure (finSum (d₁, d₂))

/-- Evaluating `sumLogTens z₁ z₂` into `Tens` and taking logarithms recovers `logConv z₁ z₂`
pointwise (Section 4, lines 423–445). -/
theorem log_toTens_sumLogTens_eq_logConv {n m : ℕ} [NeZero n] [NeZero m]
    (z₁ : Fin n → ℝ) (z₂ : Fin m → ℝ) (s : Fin (n + m - 1)) :
    Real.log ((sumLogTens z₁ z₂).toTens s) = logConv z₁ z₂ s := by
  have hsum :
      (sumLogTens z₁ z₂).toTens s =
        toTens ((LogTens.ofFinFun z₁).bind fun d₁ ↦
          (LogTens.ofFinFun z₂).bind fun d₂ ↦ LogTens.pure (finSum (d₁, d₂))) s := by
    simp [sumLogTens, LogTensQuot.ofFinFun_eq_mk, LogTensQuot.pure_eq_mk, LogTensQuot.mk_bind]
  rw [hsum, log_toTens_ofFinFun_bind_bind_pure z₁ z₂ (fun d₁ d₂ ↦ finSum (d₁, d₂)) s,
    logConv_def]

/-- Evaluating `LogTensQuot`-valued MNIST semantics along the monad morphism
`toTensHom : LogTensQuot → Tens` via `sem_map_monadHom` transfers the full AST execution
directly to `Tens` (Section 2, Table 1 and Section 4, lines 411–445). -/
theorem toTensHom_sem_mnistLogTensQuot {Image : Type}
    (digLog : Image → LogTensQuot (Fin 10)) (x y : Image) (n : ℕ) :
    toTensHom.app
        (sem (mnistInterpretation Image digLog) mnistAdditionFormula
          (.cons x (.cons y (.cons n .nil)))) =
      sem (mnistInterpretation Image (fun img ↦ (digLog img).toTens)) mnistAdditionFormula
        (.cons x (.cons y (.cons n .nil))) := by
  have h := sem_map_monadHom toTensHom
    (mnistInterpretation Image digLog)
    (mnistInterpretation Image (fun img ↦ (digLog img).toTens))
    rfl
    (fun _ _ ↦ rfl)
    (fun f xs ys hxy ↦ by cases eq_of_heq hxy; exact HEq.rfl)
    (fun f xs ys hxy ↦ by
      cases eq_of_heq hxy
      cases f
      cases xs with | cons img xs =>
      cases xs with | nil =>
      dsimp only [mnistInterpretation]
      rw [toTensHom_app]
      exact HEq.rfl)
    (fun f ms ns hmn ↦ by
      cases f
      cases ms with | cons mx ms =>
      cases ms with | nil =>
      cases ns with | cons nx ns =>
      cases ns with | nil =>
      rw [HList.map_cons, HList.map_nil] at hmn
      have hm : toTensHom.app (mx : LogTensQuot Image) = (nx : Tens Image) :=
        congrArg (fun l : HList (fun s ↦ Tens _) [MnistSort.image] ↦
          match l with | .cons a .nil => a) (eq_of_heq hmn)
      refine heq_of_eq ?_
      change toTensHom.app ((mx : LogTensQuot Image) >>= digLog) =
        ((nx : Tens Image) >>= fun img ↦ (digLog img).toTens)
      rw [toTensHom.map_bind (mx : LogTensQuot Image) digLog, hm]
      simp only [toTensHom_app]
      rfl)
    (fun R xs ys hxy ↦ by cases eq_of_heq hxy; rfl)
    (fun R _ _ _ ↦ PEmpty.elim R)
    (fun R _ _ _ ↦ PEmpty.elim R)
    (fun Q _ _ _ _ ↦ PEmpty.elim Q)
    mnistAdditionFormula
    (.cons x (.cons y (.cons n .nil)))
    (.cons x (.cons y (.cons n .nil)))
    HEq.rfl
  exact eq_of_heq h

/-- Deferred normalization theorem ("score now, normalise once at the boundary", Section 4,
lines 443–446): scoring unnormalized sum logits in $\mathcal{T}_{\log}$ via `logConv` and
applying `decSoftmax` once at the boundary produces the exact same `Dist (Fin (n + m - 1))`
distribution as normalizing $z_1$ and $z_2$ via `decSoftmax` into $\mathcal{D}$ first and pushing
forward along `finSum`. -/
theorem decSoftmax_logConv_eq_dist_map_finSum_prod {n m : ℕ} [NeZero n] [NeZero m]
    [Nonempty (Fin (n + m - 1))] (z₁ : Fin n → ℝ) (z₂ : Fin m → ℝ) :
    decSoftmax (Tens.ofFun (logConv z₁ z₂)) =
      Dist.map finSum
        (Dist.prod (decSoftmax (Tens.ofFun z₁)) (decSoftmax (Tens.ofFun z₂))) := by
  ext s
  have hconv :
      (Finset.univ : Finset (Fin (n + m - 1))).softmax (logConv z₁ z₂) s =
        ∑ p : Fin n × Fin m with finSum p = s,
          (Finset.univ : Finset (Fin n)).softmax z₁ p.1 *
            (Finset.univ : Finset (Fin m)).softmax z₂ p.2 := by
    rw [Finset.softmax_apply, exp_logConv]
    have hdenom :
        (∑ s' : Fin (n + m - 1), Real.exp (logConv z₁ z₂ s')) =
          (∑ i : Fin n, Real.exp (z₁ i)) * (∑ k : Fin m, Real.exp (z₂ k)) := by
      simp_rw [exp_logConv]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _),
        Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ ↦ ?_)
      simp only [Finset.mul_sum]
    rw [hdenom, Finset.sum_div]
    refine Finset.sum_congr rfl (fun p _ ↦ ?_)
    simp only [Finset.softmax_apply, div_mul_div_comm]
  have hfun : (⇑(Tens.ofFun (logConv z₁ z₂)) : Fin (n + m - 1) → ℝ) = logConv z₁ z₂ :=
    funext (Tens.ofFun_apply (logConv z₁ z₂))
  have hfun₁ : (⇑(Tens.ofFun z₁) : Fin n → ℝ) = z₁ := funext (Tens.ofFun_apply z₁)
  have hfun₂ : (⇑(Tens.ofFun z₂) : Fin m → ℝ) = z₂ := funext (Tens.ofFun_apply z₂)
  rw [decSoftmax_apply, hfun, hconv, ← Dist.map_def, ← bind_pure_comp, Dist.bind_def,
    Dist.bind_apply_fintype]
  simp only [Dist.pure_def, Dist.pure_apply, Dist.prod_apply, decSoftmax_apply, hfun₁, hfun₂,
    ite_mul, one_mul, zero_mul, ← Finset.sum_filter]

/-- Equality of deferred log-convolution softmax probability with the `Dist`-monad semantic readout
`sem (mnistInterpretation Image digDist) mnistAdditionFormula` at $(x, y, s)$ (Section 4,
lines 367–377 and 443–446). -/
theorem decSoftmax_logConv_apply_eq_sem_dist {Image : Type}
    (logits : Image → Fin 10 → ℝ) (x y : Image) (s : Fin 19) :
    decSoftmax (Tens.ofFun (logConv (logits x) (logits y))) s =
      sem (mnistInterpretation Image (fun img ↦ decSoftmax (Tens.ofFun (logits img))))
        mnistAdditionFormula (.cons x (.cons y (.cons s.1 .nil))) true := by
  have hdec :
      decSoftmax (Tens.ofFun (logConv (logits x) (logits y))) s =
        ∑ p : Fin 10 × Fin 10 with p.1.1 + p.2.1 = s.1,
          decSoftmax (Tens.ofFun (logits x)) p.1 * decSoftmax (Tens.ofFun (logits y)) p.2 := by
    rw [decSoftmax_logConv_eq_dist_map_finSum_prod (n := 10) (m := 10), ← Dist.map_def,
      ← bind_pure_comp, Dist.bind_def, Dist.bind_apply_fintype]
    simp only [Dist.pure_def, Dist.pure_apply, Dist.prod_apply,
      ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun p _ ↦ rfl)
    ext p
    simp [Fin.ext_iff, eq_comm]
  rw [hdec, sem_mnistAdditionFormula_dist_true]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun d₁ _ ↦ Finset.sum_congr rfl (fun d₂ _ ↦ ?_))
  dsimp only
  split_ifs <;> first | rfl | omega

end SoftmaxBridge

/-! ### 4. Multi-Digit MNIST Addition Reference Bounds (Section 6, Table 3, lines 577 & 581–586) -/

section MultiDigitReference

/-- Reference sum accuracy cap $p^{2N}$ for $N$-digit MNIST addition when a single-digit classifier
has accuracy $p \in [0, 1]$ and all $2N$ digits are classified independently (Section 6, Table 3
`\label{tab:addition}`, line 577 and lines 581–584). -/
@[expose] def multiDigitRefProb (p : ℝ) (N : ℕ) : ℝ :=
  p ^ (2 * N)

@[simp, grind =]
lemma multiDigitRefProb_def (p : ℝ) (N : ℕ) :
    multiDigitRefProb p N = p ^ (2 * N) := (rfl)

/-- Reference accuracy at $N = 1$ with $99\%$ digit accuracy: $0.99^2 = 0.9801$ ($98.01\%$,
Section 6, Table 3, line 577). -/
theorem multiDigitRefProb_one :
    multiDigitRefProb (99 / 100 : ℝ) 1 = 9801 / 10000 := by
  rw [multiDigitRefProb_def]
  norm_num

/-- Reference accuracy at $N = 2$ with $99\%$ digit accuracy: $0.99^4 = 0.96059601 \approx 96.06\%$
(Section 6, Table 3, line 577). -/
theorem multiDigitRefProb_two :
    multiDigitRefProb (99 / 100 : ℝ) 2 = 96059601 / 100000000 := by
  rw [multiDigitRefProb_def]
  norm_num

/-- Rounded percentage verification for Table 3 ($N = 2$):
$|100 \cdot 0.99^4 - 96.06| < 10^{-3}$. -/
theorem multiDigitRefProb_two_approx :
    |100 * multiDigitRefProb (99 / 100 : ℝ) 2 - 9606 / 100| < 1 / 1000 := by
  rw [multiDigitRefProb_two]
  norm_num

/-- Exact reference accuracy at $N = 4$ with $99\%$ digit accuracy: $0.99^8 = (99/100)^8$
(Section 6, Table 3, line 577). -/
theorem multiDigitRefProb_four :
    multiDigitRefProb (99 / 100 : ℝ) 4 = (99 : ℝ) ^ 8 / 100 ^ 8 := by
  rw [multiDigitRefProb_def]
  norm_num

/-- Rounded percentage verification for Table 3 ($N = 4$): $|100 \cdot 0.99^8 - 92.27| < 0.01$. -/
theorem multiDigitRefProb_four_approx :
    |100 * multiDigitRefProb (99 / 100 : ℝ) 4 - 9227 / 100| < 1 / 100 := by
  rw [multiDigitRefProb_four]
  norm_num

/-- Maximum sum of two four-digit base-$10$ numbers in the $N = 4$ column:
$(10^4 - 1) + (10^4 - 1) = 9999 + 9999 = 19998$ (Section 6, line 581). -/
theorem maxFourDigitSum_eq : (10 ^ 4 - 1) + (10 ^ 4 - 1) = 19998 := by
  decide

/-- Categorical derivation of the $p^{2N}$ cap via `forallFinsetQuant_dist_true`: when $2N$
independent digit correctness events each hold with probability $p$, universal conjunction over all
$2N$ digits has truth probability `multiDigitRefProb p N`. -/
theorem forallFinsetQuant_dist_const {N : ℕ} (p : ℝ) (ρ : Fin (2 * N) → Dist Bool)
    (hconst : ∀ i : Fin (2 * N), ρ i true = p) :
    forallFinsetQuant (Finset.univ : Finset (Fin (2 * N))) ρ true =
      multiDigitRefProb p N := by
  rw [forallFinsetQuant_dist_true, multiDigitRefProb_def]
  simp [hconst]

/-- Categorical upper bound for the $p^{2N}$ cap via `forallFinsetQuant_dist_true`: if every
digit correctness event among $2N$ digits has probability at most $p$, then universal conjunction
has truth probability at most `multiDigitRefProb p N`. -/
theorem forallFinsetQuant_dist_le {N : ℕ} (p : ℝ) (ρ : Fin (2 * N) → Dist Bool)
    (hle : ∀ i : Fin (2 * N), ρ i true ≤ p) :
    forallFinsetQuant (Finset.univ : Finset (Fin (2 * N))) ρ true ≤
      multiDigitRefProb p N := by
  rw [forallFinsetQuant_dist_true, multiDigitRefProb_def]
  have hprod : ∀ s : Finset (Fin (2 * N)), (∏ i ∈ s, ρ i true) ≤ ∏ _i ∈ s, p := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a) ih
          (Finset.prod_nonneg fun i _ ↦ (ρ i).nonneg true)
          ((ρ a).nonneg true |>.trans (hle a))
  simpa using hprod Finset.univ

/-- Non-degenerate joint-hypothesis witness (`N = 2`, `p = 99 / 100`) for
`forallFinsetQuant_dist_const` and `forallFinsetQuant_dist_le`. -/
theorem forallFinsetQuant_dist_ref_witness :
    let p : Set.Icc (0 : ℝ) 1 := ⟨99 / 100, by norm_num, by norm_num⟩
    let ρ : Fin (2 * 2) → Dist Bool := fun _ ↦ Dist.ofTrueProb p
    forallFinsetQuant (Finset.univ : Finset (Fin (2 * 2))) ρ true =
      96059601 / 100000000 := by
  intro p ρ
  rw [forallFinsetQuant_dist_const (99 / 100 : ℝ) ρ (fun _ ↦ Dist.ofTrueProb_true p),
    multiDigitRefProb_two]

end MultiDigitReference

end Papers.arxiv_2606_19279
