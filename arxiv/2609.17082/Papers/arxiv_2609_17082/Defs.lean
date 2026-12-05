module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.AlgebraicSets

/-!
# Algebraic Communication Protocols, Scanners, and Bounded-Time BSS Models

This module formalizes the communication and computation models of `arXiv:2609.17082` (*Tight Lower
Bounds for Algebraic Communication and Applications*) inside `namespace Papers.arxiv_2609_17082`
under standard Lean axioms:

* **Polynomial and rational evaluation representations (§2.1, §8.3)**:
  Abelson polynomial-evaluation representations (`PolyEvalRepr`) and communication complexity
  $c(g)$ (`polyCommComplexity`), and rational-evaluation representations (`RatEvalRepr`) and
  communication complexity $c_{\mathrm{rat}}(g)$ (`ratCommComplexity`).
* **Deterministic and probabilistic set-recognition protocols (§2.2, §3)**:
  Grigoriev deterministic and bounded-error probabilistic set-recognition protocols over
  $\mathbb{R}$ (`RealProtocolTree`, `RealDetProtocol`, `dccReal`, `RealProbProtocol`, `pccReal`),
  over arbitrary fields and $\mathbb{C}$ (`ZeroTestProtocolTree`, `ZeroTestDetProtocol`,
  `ComplexDetProtocol`, `dccField`, `dccComplex`, `ZeroTestProbProtocol`, `ComplexProbProtocol`,
  `pccField`, `pccComplex`), and promise variants (`dccRealOn`, `dccFieldOn`, `dccComplexOn`).
* **Algebraic scanners (§7)**:
  deterministic and probabilistic $(\ell, t)$-algebraic scanners over $\mathbb{R}$ and fields /
  $\mathbb{C}$ (`RealScannerTree`, `RealAlgScanner`, `IsLTRealScanner`, `RealProbScanner`,
  `IsLTRealProbScanner`, `ZeroTestScannerTree`, `ZeroTestAlgScanner`, `ComplexAlgScanner`,
  `ZeroTestProbScanner`, `ComplexProbScanner`, `IsLTZeroTestProbScanner`).
* **Bounded-time BSS machines and communication protocols (§8)**:
  bounded-time BSS computation trees and machines (`BSSArithOp`, `BSSTree`, `BSSMachine`), and
  deterministic and probabilistic BSS communication protocols (`BSSProtocolTree`, `BSSDetProtocol`,
  `bssDccReal`, `BSSProbProtocol`, `bssPccReal`).
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Matrix ENNReal
open Polynomial MvPolynomial

/-! ### Communication complexity of polynomial and rational evaluation (§2.1, §8.3) -/

/-- **Polynomial-evaluation representation** of $g \in F[X, Y]$ with message counts $(r_1, r_2)$
(Definition 2.6, `main.tex:437-447`): $g(X, Y) = P(a_1(X), \dots, a_{r_1}(X), b_1(Y), \dots,
b_{r_2}(Y))$. -/
structure PolyEvalRepr {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) (r₁ r₂ : ℕ) where
  /-- Alice's message polynomials $a_1, \dots, a_{r_1} \in F[X]$. -/
  a : Fin r₁ → MvPolynomial (Fin n) F
  /-- Bob's message polynomials $b_1, \dots, b_{r_2} \in F[Y]$. -/
  b : Fin r₂ → MvPolynomial (Fin n) F
  /-- Referee's combining polynomial $P \in F[z_1, \dots, z_{r_1 + r_2}]$. -/
  P : MvPolynomial (Fin r₁ ⊕ Fin r₂) F
  /-- Exact algebraic representation identity in $F[X, Y]$. -/
  eq_comp :
    g = MvPolynomial.aeval
      (Sum.elim (fun i ↦ MvPolynomial.rename Sum.inl (a i))
        (fun j ↦ MvPolynomial.rename Sum.inr (b j))) P

/-- Trivial coordinate-broadcasting representation of $g \in F[X, Y]$ with $(n, n)$ messages. -/
noncomputable def PolyEvalRepr.trivial {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) : PolyEvalRepr g n n where
  a i := MvPolynomial.X i
  b j := MvPolynomial.X j
  P := g
  eq_comp := by
    have hmap :
        Sum.elim (fun i : Fin n ↦ MvPolynomial.rename (Sum.inl : Fin n → Fin n ⊕ Fin n) (.X i))
          (fun j : Fin n ↦ MvPolynomial.rename (Sum.inr : Fin n → Fin n ⊕ Fin n) (.X j)) =
        (MvPolynomial.X : Fin n ⊕ Fin n → MvPolynomial (Fin n ⊕ Fin n) F) := by
      ext k; rcases k with i | j <;> simp
    rw [hmap, MvPolynomial.aeval_X_left_apply]

/-- **Communication complexity** $c(g)$ of evaluating a polynomial $g \in F[X, Y]$
(Definition 2.6, `main.tex:446`): the minimum cost $r_1 + r_2$ of a `PolyEvalRepr`. -/
@[expose] noncomputable def polyCommComplexity {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) : ℕ :=
  sInf {k : ℕ | ∃ r₁ r₂ : ℕ, r₁ + r₂ = k ∧ Nonempty (PolyEvalRepr g r₁ r₂)}

theorem polyCommComplexity_le_of_repr {F : Type*} [CommSemiring F] {n r₁ r₂ : ℕ}
    {g : MvPolynomial (Fin n ⊕ Fin n) F} (R : PolyEvalRepr g r₁ r₂) :
    polyCommComplexity g ≤ r₁ + r₂ :=
  Nat.sInf_le ⟨r₁, r₂, rfl, ⟨R⟩⟩

theorem le_polyCommComplexity_iff {F : Type*} [CommSemiring F] {n : ℕ}
    (g : MvPolynomial (Fin n ⊕ Fin n) F) (m : ℕ) :
    m ≤ polyCommComplexity g ↔
      ∀ r₁ r₂ : ℕ, Nonempty (PolyEvalRepr g r₁ r₂) → m ≤ r₁ + r₂ := by
  have hne : {k : ℕ | ∃ r₁ r₂ : ℕ, r₁ + r₂ = k ∧ Nonempty (PolyEvalRepr g r₁ r₂)}.Nonempty :=
    ⟨n + n, n, n, rfl, ⟨PolyEvalRepr.trivial g⟩⟩
  refine ⟨fun h r₁ r₂ ⟨R⟩ ↦ h.trans (polyCommComplexity_le_of_repr R), fun h ↦ ?_⟩
  obtain ⟨r₁, r₂, hr, hR⟩ := Nat.sInf_mem hne
  rw [polyCommComplexity, ← hr]
  exact h r₁ r₂ hR

theorem polyCommComplexity_eq_of_nonempty_iff {F₁ F₂ : Type*} [CommSemiring F₁] [CommSemiring F₂]
    {n₁ n₂ : ℕ} {g₁ : MvPolynomial (Fin n₁ ⊕ Fin n₁) F₁}
    {g₂ : MvPolynomial (Fin n₂ ⊕ Fin n₂) F₂}
    (h : ∀ r₁ r₂ : ℕ, Nonempty (PolyEvalRepr g₁ r₁ r₂) ↔ Nonempty (PolyEvalRepr g₂ r₁ r₂)) :
    polyCommComplexity g₁ = polyCommComplexity g₂ := by
  apply le_antisymm
  · rw [le_polyCommComplexity_iff]
    intro r₁ r₂ hr₂
    exact (le_polyCommComplexity_iff g₁ _).mp le_rfl r₁ r₂ ((h r₁ r₂).mpr hr₂)
  · rw [le_polyCommComplexity_iff]
    intro r₁ r₂ hr₁
    exact (le_polyCommComplexity_iff g₂ _).mp le_rfl r₁ r₂ ((h r₁ r₂).mp hr₁)

/-- **Rational-evaluation representation** of $g \in F(X, Y)$ with message counts $(r_1, r_2)$
(Lemma 8.5, `main.tex:2421-2430`): $g(X, Y) = Q(a(X), b(Y))$ where $Q = Q_{\mathrm{num}} /
Q_{\mathrm{den}} \in F(A, B)$ has nonvanishing denominator at $(a(X), b(Y))$. -/
structure RatEvalRepr {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (r₁ r₂ : ℕ) where
  /-- Alice's rational messages $a_1, \dots, a_{r_1} \in F(X)$. -/
  a : Fin r₁ → FractionRing (MvPolynomial (Fin n) F)
  /-- Bob's rational messages $b_1, \dots, b_{r_2} \in F(Y)$. -/
  b : Fin r₂ → FractionRing (MvPolynomial (Fin n) F)
  /-- Numerator polynomial of $Q \in F(A, B)$. -/
  QNum : MvPolynomial (Fin r₁ ⊕ Fin r₂) F
  /-- Denominator polynomial of $Q \in F(A, B)$. -/
  QDen : MvPolynomial (Fin r₁ ⊕ Fin r₂) F
  /-- Nonvanishing of $Q_{\mathrm{den}}(a(X), b(Y))$ in $F(X, Y)$. -/
  den_ne_zero : evalRatTuple a b QDen ≠ 0
  /-- Exact rational representation identity in $F(X, Y)$. -/
  eq_comp : g = evalRatTuple a b QNum / evalRatTuple a b QDen

/-- Trivial coordinate-broadcasting rational representation of $g \in F(X, Y)$ with $(n, n)$
messages. -/
noncomputable def RatEvalRepr.trivial {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) : RatEvalRepr g n n := by
  let a₀ : Fin n → FractionRing (MvPolynomial (Fin n) F) := fun i ↦
    algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.X i)
  let b₀ : Fin n → FractionRing (MvPolynomial (Fin n) F) := fun j ↦
    algebraMap (MvPolynomial (Fin n) F) _ (MvPolynomial.X j)
  have hev (p : MvPolynomial (Fin n ⊕ Fin n) F) :
      evalRatTuple a₀ b₀ p =
        algebraMap (MvPolynomial (Fin n ⊕ Fin n) F)
          (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [evalRatTuple_C, ← MvPolynomial.algebraMap_eq,
        IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n ⊕ Fin n) F)
          (FractionRing (MvPolynomial (Fin n ⊕ Fin n) F))]
    | add q r hq hr => simp [hq, hr]
    | mul_X q k hq => rcases k with i | j <;> simp [hq, a₀, b₀]
  let pq := IsLocalization.sec (nonZeroDivisors (MvPolynomial (Fin n ⊕ Fin n) F)) g
  have hden_ne :
      evalRatTuple a₀ b₀ pq.2.1 ≠ 0 := by
    rw [hev]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors pq.2.2
  exact
    { a := a₀
      b := b₀
      QNum := pq.1
      QDen := pq.2.1
      den_ne_zero := hden_ne
      eq_comp := by
        rw [hev, hev, eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors pq.2.2),
          mul_comm]
        exact (IsLocalization.sec_spec' (nonZeroDivisors (MvPolynomial (Fin n ⊕ Fin n) F)) g).symm }

/-- Rational evaluation communication complexity $c_{\mathrm{rat}}(g)$ (Lemma 8.5). -/
@[expose] noncomputable def ratCommComplexity {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) : ℕ :=
  sInf {k : ℕ | ∃ r₁ r₂ : ℕ, r₁ + r₂ = k ∧ Nonempty (RatEvalRepr g r₁ r₂)}

theorem ratCommComplexity_le_of_repr {F : Type*} [Field F] {n r₁ r₂ : ℕ}
    {g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)} (R : RatEvalRepr g r₁ r₂) :
    ratCommComplexity g ≤ r₁ + r₂ :=
  Nat.sInf_le ⟨r₁, r₂, rfl, ⟨R⟩⟩

theorem le_ratCommComplexity_iff {F : Type*} [Field F] {n : ℕ}
    (g : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)) (m : ℕ) :
    m ≤ ratCommComplexity g ↔
      ∀ r₁ r₂ : ℕ, Nonempty (RatEvalRepr g r₁ r₂) → m ≤ r₁ + r₂ := by
  have hne : {k : ℕ | ∃ r₁ r₂ : ℕ, r₁ + r₂ = k ∧ Nonempty (RatEvalRepr g r₁ r₂)}.Nonempty :=
    ⟨n + n, n, n, rfl, ⟨RatEvalRepr.trivial g⟩⟩
  refine ⟨fun h r₁ r₂ ⟨R⟩ ↦ h.trans (ratCommComplexity_le_of_repr R), fun h ↦ ?_⟩
  obtain ⟨r₁, r₂, hr, hR⟩ := Nat.sInf_mem hne
  rw [ratCommComplexity, ← hr]
  exact h r₁ r₂ hR

theorem ratCommComplexity_eq_of_nonempty_iff {F : Type*} [Field F] {n : ℕ}
    {g₁ g₂ : FractionRing (MvPolynomial (Fin n ⊕ Fin n) F)}
    (h : ∀ r₁ r₂ : ℕ, Nonempty (RatEvalRepr g₁ r₁ r₂) ↔ Nonempty (RatEvalRepr g₂ r₁ r₂)) :
    ratCommComplexity g₁ = ratCommComplexity g₂ := by
  apply le_antisymm
  · rw [le_ratCommComplexity_iff]
    intro r₁ r₂ hr₂
    exact (le_ratCommComplexity_iff g₁ _).mp le_rfl r₁ r₂ ((h r₁ r₂).mpr hr₂)
  · rw [le_ratCommComplexity_iff]
    intro r₁ r₂ hr₁
    exact (le_ratCommComplexity_iff g₂ _).mp le_rfl r₁ r₂ ((h r₁ r₂).mp hr₁)

/-! ### Deterministic and probabilistic set-recognition protocols (§2.2) -/

/-- Party speaking at an internal node of an algebraic communication protocol. -/
inductive Party : Type
  | alice
  | bob
  deriving DecidableEq, Repr

/-- Subtree at transcript prefix length `m` (level `m + 1`) of a deterministic algebraic
set-recognition protocol over $\mathbb{R}$ with `{< 0, = 0, > 0}` branching
(Definition 2.8, `main.tex:470-490`). -/
inductive RealProtocolTree (n : ℕ) : ℕ → Type
  | leaf {m : ℕ} (accept : Bool) : RealProtocolTree n m
  | node {m : ℕ} (speaker : Party) (msg : MvPolynomial (Fin n) ℝ)
      (test : MvPolynomial (Fin (m + 1)) ℝ)
      (ltChild eqChild gtChild : RealProtocolTree n (m + 1)) :
      RealProtocolTree n m

/-- Deterministic communication protocol over $\mathbb{R}$ on $n$-variable inputs. -/
abbrev RealDetProtocol (n : ℕ) : Type := RealProtocolTree n 0

/-- Maximum number of internal nodes along any root-to-leaf path (`main.tex:488`). -/
@[expose] def RealProtocolTree.cost {n : ℕ} : ∀ {m : ℕ}, RealProtocolTree n m → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ _ ltC eqC gtC => 1 + max ltC.cost (max eqC.cost gtC.cost)

@[simp]
theorem RealProtocolTree.cost_leaf {n m : ℕ} (acc : Bool) :
    (RealProtocolTree.leaf acc : RealProtocolTree n m).cost = 0 :=
  rfl

@[simp]
theorem RealProtocolTree.cost_node {n m : ℕ} (sp : Party) (msg : MvPolynomial (Fin n) ℝ)
    (test : MvPolynomial (Fin (m + 1)) ℝ)
    (ltC eqC gtC : RealProtocolTree n (m + 1)) :
    (RealProtocolTree.node sp msg test ltC eqC gtC).cost =
      1 + max ltC.cost (max eqC.cost gtC.cost) :=
  rfl

/-- Evaluation of a `RealProtocolTree` from a given transcript prefix `tr : Fin m → ℝ`. -/
@[expose] noncomputable def RealProtocolTree.evalFrom {n : ℕ} :
    ∀ {m : ℕ}, RealProtocolTree n m → (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → Bool
  | _, .leaf acc, _, _ => acc
  | _, .node sp msg test ltC eqC gtC, tr, u =>
    let h := match sp with
      | .alice => MvPolynomial.eval u.1 msg
      | .bob => MvPolynomial.eval u.2 msg
    let tr' := Fin.snoc tr h
    let tval := MvPolynomial.eval tr' test
    if tval < 0 then ltC.evalFrom tr' u
    else if tval = 0 then eqC.evalFrom tr' u
    else gtC.evalFrom tr' u

@[simp]
theorem RealProtocolTree.evalFrom_leaf {n m : ℕ} (acc : Bool) (tr : Fin m → ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (RealProtocolTree.leaf acc).evalFrom tr u = acc :=
  rfl

@[simp]
theorem RealProtocolTree.evalFrom_node {n m : ℕ} (sp : Party) (msg : MvPolynomial (Fin n) ℝ)
    (test : MvPolynomial (Fin (m + 1)) ℝ)
    (ltC eqC gtC : RealProtocolTree n (m + 1))
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (RealProtocolTree.node sp msg test ltC eqC gtC).evalFrom tr u =
      let h := match sp with
        | .alice => MvPolynomial.eval u.1 msg
        | .bob => MvPolynomial.eval u.2 msg
      let tr' := Fin.snoc tr h
      let tval := MvPolynomial.eval tr' test
      if tval < 0 then ltC.evalFrom tr' u
      else if tval = 0 then eqC.evalFrom tr' u
      else gtC.evalFrom tr' u :=
  rfl

/-- Output (`true` = Accept, `false` = Reject) of a deterministic real protocol on `(X, Y)`. -/
@[expose] noncomputable def RealDetProtocol.eval {n : ℕ} (C : RealDetProtocol n)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : Bool :=
  RealProtocolTree.evalFrom C Fin.elim0 u

@[simp]
theorem RealDetProtocol.eval_leaf {n : ℕ} (acc : Bool) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    RealDetProtocol.eval (.leaf acc) u = acc :=
  rfl

@[simp]
theorem RealDetProtocol.eval_node {n : ℕ} (sp : Party) (msg : MvPolynomial (Fin n) ℝ)
    (test : MvPolynomial (Fin 1) ℝ) (ltC eqC gtC : RealProtocolTree n 1)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    RealDetProtocol.eval (.node sp msg test ltC eqC gtC) u =
      (RealProtocolTree.node sp msg test ltC eqC gtC).evalFrom Fin.elim0 u :=
  rfl

theorem RealDetProtocol.eval_eq_evalFrom_of_eq {n : ℕ} (C : RealDetProtocol n)
    (tr : Fin 0 → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    C.eval u = C.evalFrom tr u := by
  have htr : tr = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst htr
  rfl

/-- Protocol `C` recognizes `S ⊆ ℝ^n × ℝ^n` (`main.tex:487`). -/
@[expose] def RealDetProtocol.recognizes {n : ℕ} (C : RealDetProtocol n)
    (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ u, (C.eval u = true) ↔ u ∈ S

/-- Protocol `C` recognizes `S` under input promise `P ⊆ ℝ^n × ℝ^n` (Observation 3.1). -/
@[expose] def RealDetProtocol.recognizesOn {n : ℕ} (C : RealDetProtocol n)
    (P S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ u ∈ P, (C.eval u = true) ↔ u ∈ S

/-- **Deterministic communication complexity** $\mathrm{DCC}_{\mathbb{R}}(S) \in \mathbb{N}_\infty$
(Definition 2.8, `main.tex:489`). -/
@[expose] noncomputable def dccReal {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : ℕ∞ :=
  ⨅ (C : RealDetProtocol n) (_ : C.recognizes S), (C.cost : ℕ∞)

/-- Promise deterministic communication complexity over $\mathbb{R}$. -/
@[expose] noncomputable def dccRealOn {n : ℕ} (P S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : ℕ∞ :=
  ⨅ (C : RealDetProtocol n) (_ : C.recognizesOn P S), (C.cost : ℕ∞)

/-- **Probabilistic communication protocol** over $\mathbb{R}$ (Definition 2.9, `main.tex:508-524`):
a finite distribution with positive weights $\mu_1, \dots, \mu_N > 0$, $\sum_i \mu_i = 1$, over
deterministic protocols. -/
structure RealProbProtocol (n : ℕ) where
  /-- Number of deterministic protocols $N$ in the support. -/
  numProtocols : ℕ
  /-- Indexed family of deterministic protocols $C_1, \dots, C_N$. -/
  protocols : Fin numProtocols → RealDetProtocol n
  /-- Probability weights $\mu_1, \dots, \mu_N$. -/
  weights : Fin numProtocols → ℝ
  /-- Every weight in the finite support is strictly positive. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Weights sum to $1$. -/
  sum_weights : ∑ i, weights i = 1

/-- Worst-case cost $\max_i \mathrm{cost}(C_i)$ of a real probabilistic protocol
(`main.tex:521`). -/
@[expose] def RealProbProtocol.cost {n : ℕ} (P : RealProbProtocol n) : ℕ :=
  Finset.univ.sup fun i ↦ (P.protocols i).cost

@[simp]
theorem RealProbProtocol.cost_mk {n N : ℕ} (prots : Fin N → RealDetProtocol n)
    (w : Fin N → ℝ) (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    (RealProbProtocol.mk N prots w hpos hsum).cost =
      Finset.univ.sup fun i ↦ (prots i).cost :=
  rfl

theorem RealProbProtocol.cost_le_iff {n : ℕ} (P : RealProbProtocol n) (k : ℕ) :
    P.cost ≤ k ↔ ∀ i : Fin P.numProtocols, (P.protocols i).cost ≤ k := by
  simp [RealProbProtocol.cost]

/-- Acceptance probability $\Pr_\mu[\mathcal{C} \text{ accepts } u]$ over $\mathbb{R}$. -/
@[expose] noncomputable def RealProbProtocol.acceptProb {n : ℕ} (P : RealProbProtocol n)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin P.numProtocols, if (P.protocols i).eval u then P.weights i else 0

/-- Bounded-error recognition $\Pr_\mu[\mathcal{C} \text{ accepts } u \iff u \in S] \ge 2/3$
(`main.tex:518`). -/
@[expose] def RealProbProtocol.recognizesBoundedError {n : ℕ} (P : RealProbProtocol n)
    (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ u, (2 : ℝ) / 3 ≤
    ∑ i : Fin P.numProtocols,
      @ite _ ((P.protocols i).eval u = true ↔ u ∈ S) (Classical.propDecidable _) (P.weights i) 0

/-- **Probabilistic communication complexity** $\mathrm{PCC}_{\mathbb{R}}(S) \in \mathbb{N}_\infty$
(Definition 2.9, `main.tex:522`). -/
@[expose] noncomputable def pccReal {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : ℕ∞ :=
  ⨅ (P : RealProbProtocol n) (_ : P.recognizesBoundedError S), (P.cost : ℕ∞)

/-- Subtree at transcript prefix length `m` of a deterministic zero-test communication protocol
over a field `F` with `{= 0, ≠ 0}` branching (Definition 2.8 for $\mathbb{C}$ and Observation 3.2
for arbitrary fields). -/
inductive ZeroTestProtocolTree.{u} (F : Type u) [CommSemiring F] (n : ℕ) : ℕ → Type u
  | leaf {m : ℕ} (accept : Bool) : ZeroTestProtocolTree F n m
  | node {m : ℕ} (speaker : Party) (msg : MvPolynomial (Fin n) F)
      (test : MvPolynomial (Fin (m + 1)) F)
      (zeroChild nonzeroChild : ZeroTestProtocolTree F n (m + 1)) :
      ZeroTestProtocolTree F n m

/-- Deterministic zero-test communication protocol over `F`. -/
abbrev ZeroTestDetProtocol.{u} (F : Type u) [CommSemiring F] (n : ℕ) : Type u :=
  ZeroTestProtocolTree F n 0

/-- Deterministic algebraic communication protocol over $\mathbb{C}$. -/
abbrev ComplexDetProtocol (n : ℕ) : Type := ZeroTestDetProtocol ℂ n

/-- Maximum number of internal nodes along any root-to-leaf path of a `ZeroTestProtocolTree`. -/
@[expose] def ZeroTestProtocolTree.cost {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestProtocolTree F n m → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ _ zC nzC => 1 + max zC.cost nzC.cost

@[simp]
theorem ZeroTestProtocolTree.cost_leaf {F : Type*} [CommSemiring F] {n m : ℕ} (acc : Bool) :
    (ZeroTestProtocolTree.leaf acc : ZeroTestProtocolTree F n m).cost = 0 :=
  rfl

@[simp]
theorem ZeroTestProtocolTree.cost_node {F : Type*} [CommSemiring F] {n m : ℕ}
    (sp : Party) (msg : MvPolynomial (Fin n) F) (test : MvPolynomial (Fin (m + 1)) F)
    (zC nzC : ZeroTestProtocolTree F n (m + 1)) :
    (ZeroTestProtocolTree.node sp msg test zC nzC).cost = 1 + max zC.cost nzC.cost :=
  rfl

/-- Evaluation of a `ZeroTestProtocolTree` from transcript prefix `tr : Fin m → F`. -/
@[expose] noncomputable def ZeroTestProtocolTree.evalFrom {F : Type*} [CommSemiring F] {n : ℕ} :
    ∀ {m : ℕ}, ZeroTestProtocolTree F n m → (Fin m → F) → (Fin n → F) × (Fin n → F) → Bool
  | _, .leaf acc, _, _ => acc
  | _, .node sp msg test zC nzC, tr, u =>
    let h := match sp with
      | .alice => MvPolynomial.eval u.1 msg
      | .bob => MvPolynomial.eval u.2 msg
    let tr' := Fin.snoc tr h
    @ite _ (MvPolynomial.eval tr' test = 0) (Classical.propDecidable _)
      (zC.evalFrom tr' u) (nzC.evalFrom tr' u)

@[simp]
theorem ZeroTestProtocolTree.evalFrom_leaf {F : Type*} [CommSemiring F] {n m : ℕ}
    (acc : Bool) (tr : Fin m → F) (u : (Fin n → F) × (Fin n → F)) :
    (ZeroTestProtocolTree.leaf acc).evalFrom tr u = acc :=
  rfl

@[simp]
theorem ZeroTestProtocolTree.evalFrom_node {F : Type*} [CommSemiring F] {n m : ℕ}
    (sp : Party) (msg : MvPolynomial (Fin n) F) (test : MvPolynomial (Fin (m + 1)) F)
    (zC nzC : ZeroTestProtocolTree F n (m + 1))
    (tr : Fin m → F) (u : (Fin n → F) × (Fin n → F)) :
    (ZeroTestProtocolTree.node sp msg test zC nzC).evalFrom tr u =
      let h := match sp with
        | .alice => MvPolynomial.eval u.1 msg
        | .bob => MvPolynomial.eval u.2 msg
      let tr' := Fin.snoc tr h
      @ite _ (MvPolynomial.eval tr' test = 0) (Classical.propDecidable _)
        (zC.evalFrom tr' u) (nzC.evalFrom tr' u) :=
  rfl

/-- Output of a deterministic zero-test protocol on `(X, Y) ∈ F^n × F^n`. -/
@[expose] noncomputable def ZeroTestDetProtocol.eval {F : Type*} [CommSemiring F] {n : ℕ}
    (C : ZeroTestDetProtocol F n) (u : (Fin n → F) × (Fin n → F)) : Bool :=
  ZeroTestProtocolTree.evalFrom C Fin.elim0 u

@[simp]
theorem ZeroTestDetProtocol.eval_leaf {F : Type*} [CommSemiring F] {n : ℕ}
    (acc : Bool) (u : (Fin n → F) × (Fin n → F)) :
    ZeroTestDetProtocol.eval (.leaf acc) u = acc :=
  rfl

@[simp]
theorem ZeroTestDetProtocol.eval_node {F : Type*} [CommSemiring F] {n : ℕ}
    (sp : Party) (msg : MvPolynomial (Fin n) F) (test : MvPolynomial (Fin 1) F)
    (zC nzC : ZeroTestProtocolTree F n 1) (u : (Fin n → F) × (Fin n → F)) :
    ZeroTestDetProtocol.eval (.node sp msg test zC nzC) u =
      (ZeroTestProtocolTree.node sp msg test zC nzC).evalFrom Fin.elim0 u :=
  rfl

theorem ZeroTestDetProtocol.eval_eq_evalFrom_of_eq {F : Type*} [CommSemiring F] {n : ℕ}
    (C : ZeroTestDetProtocol F n) (tr : Fin 0 → F) (u : (Fin n → F) × (Fin n → F)) :
    C.eval u = C.evalFrom tr u := by
  have htr : tr = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst htr
  rfl

/-- Protocol `C` recognizes `S ⊆ F^n × F^n`. -/
@[expose] def ZeroTestDetProtocol.recognizes {F : Type*} [CommSemiring F] {n : ℕ}
    (C : ZeroTestDetProtocol F n) (S : Set ((Fin n → F) × (Fin n → F))) : Prop :=
  ∀ u, (C.eval u = true) ↔ u ∈ S

/-- Protocol `C` recognizes `S` under promise `P ⊆ F^n × F^n`. -/
@[expose] def ZeroTestDetProtocol.recognizesOn {F : Type*} [CommSemiring F] {n : ℕ}
    (C : ZeroTestDetProtocol F n) (P S : Set ((Fin n → F) × (Fin n → F))) : Prop :=
  ∀ u ∈ P, (C.eval u = true) ↔ u ∈ S

/-- Deterministic zero-test communication complexity $\mathrm{DCC}_F(S) \in \mathbb{N}_\infty$. -/
@[expose] noncomputable def dccField {F : Type*} [CommSemiring F] {n : ℕ}
    (S : Set ((Fin n → F) × (Fin n → F))) : ℕ∞ :=
  ⨅ (C : ZeroTestDetProtocol F n) (_ : C.recognizes S), (C.cost : ℕ∞)

/-- Promise deterministic zero-test communication complexity over `F`. -/
@[expose] noncomputable def dccFieldOn {F : Type*} [CommSemiring F] {n : ℕ}
    (P S : Set ((Fin n → F) × (Fin n → F))) : ℕ∞ :=
  ⨅ (C : ZeroTestDetProtocol F n) (_ : C.recognizesOn P S), (C.cost : ℕ∞)

/-- **Deterministic communication complexity** $\mathrm{DCC}_{\mathbb{C}}(S)$ over $\mathbb{C}$. -/
noncomputable abbrev dccComplex {n : ℕ} (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) : ℕ∞ :=
  dccField S

/-- Promise deterministic communication complexity over $\mathbb{C}$. -/
noncomputable abbrev dccComplexOn {n : ℕ} (P S : Set ((Fin n → ℂ) × (Fin n → ℂ))) : ℕ∞ :=
  dccFieldOn P S

/-- Probabilistic zero-test communication protocol over a field `F` (Definition 2.9). -/
structure ZeroTestProbProtocol (F : Type*) [CommSemiring F] (n : ℕ) where
  /-- Number of deterministic protocols $N$ in the support. -/
  numProtocols : ℕ
  /-- Deterministic protocols $C_1, \dots, C_N$. -/
  protocols : Fin numProtocols → ZeroTestDetProtocol F n
  /-- Probability weights $\mu_1, \dots, \mu_N$. -/
  weights : Fin numProtocols → ℝ
  /-- Positive weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Weights sum to $1$. -/
  sum_weights : ∑ i, weights i = 1

/-- Probabilistic communication protocol over $\mathbb{C}$. -/
abbrev ComplexProbProtocol (n : ℕ) : Type := ZeroTestProbProtocol ℂ n

/-- Worst-case cost of a `ZeroTestProbProtocol`. -/
@[expose] def ZeroTestProbProtocol.cost {F : Type*} [CommSemiring F] {n : ℕ}
    (P : ZeroTestProbProtocol F n) : ℕ :=
  Finset.univ.sup fun i ↦ (P.protocols i).cost

@[simp]
theorem ZeroTestProbProtocol.cost_mk {F : Type*} [CommSemiring F] {n N : ℕ}
    (prots : Fin N → ZeroTestDetProtocol F n) (w : Fin N → ℝ)
    (hpos : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1) :
    (ZeroTestProbProtocol.mk N prots w hpos hsum).cost =
      Finset.univ.sup fun i ↦ (prots i).cost :=
  rfl

theorem ZeroTestProbProtocol.cost_le_iff {F : Type*} [CommSemiring F] {n : ℕ}
    (P : ZeroTestProbProtocol F n) (k : ℕ) :
    P.cost ≤ k ↔ ∀ i : Fin P.numProtocols, (P.protocols i).cost ≤ k := by
  simp [ZeroTestProbProtocol.cost]

/-- Acceptance probability of a `ZeroTestProbProtocol` on `u`. -/
@[expose] noncomputable def ZeroTestProbProtocol.acceptProb {F : Type*} [CommSemiring F] {n : ℕ}
    (P : ZeroTestProbProtocol F n) (u : (Fin n → F) × (Fin n → F)) : ℝ :=
  ∑ i : Fin P.numProtocols, if (P.protocols i).eval u then P.weights i else 0

/-- Bounded-error recognition $\Pr_\mu[\mathcal{C} \text{ accepts } u \iff u \in S] \ge 2/3$. -/
@[expose] def ZeroTestProbProtocol.recognizesBoundedError {F : Type*} [CommSemiring F] {n : ℕ}
    (P : ZeroTestProbProtocol F n) (S : Set ((Fin n → F) × (Fin n → F))) : Prop :=
  ∀ u, (2 : ℝ) / 3 ≤
    ∑ i : Fin P.numProtocols,
      @ite _ ((P.protocols i).eval u = true ↔ u ∈ S) (Classical.propDecidable _) (P.weights i) 0

/-- Probabilistic zero-test communication complexity $\mathrm{PCC}_F(S) \in \mathbb{N}_\infty$. -/
@[expose] noncomputable def pccField {F : Type*} [CommSemiring F] {n : ℕ}
    (S : Set ((Fin n → F) × (Fin n → F))) : ℕ∞ :=
  ⨅ (P : ZeroTestProbProtocol F n) (_ : P.recognizesBoundedError S), (P.cost : ℕ∞)

/-- **Probabilistic communication complexity** $\mathrm{PCC}_{\mathbb{C}}(S)$ over $\mathbb{C}$. -/
noncomputable abbrev pccComplex {n : ℕ} (S : Set ((Fin n → ℂ) × (Fin n → ℂ))) : ℕ∞ :=
  pccField S

/-! ### Algebraic scanners (§7) -/

/-- Computation tree of a deterministic algebraic scanner over $\mathbb{R}$ scanning `rem` remaining
coordinates with current memory length `memLen` (Definition 7.1, `main.tex:2169-2179`). -/
inductive RealScannerTree : ℕ → ℕ → Type
  | done {memLen : ℕ} (accept : Bool) : RealScannerTree 0 memLen
  | stepNoAppendNoQuery {rem memLen : ℕ}
      (next : RealScannerTree rem memLen) :
      RealScannerTree (rem + 1) memLen
  | stepAppendNoQuery {rem memLen : ℕ} (f : ℝ[X])
      (next : RealScannerTree rem (memLen + 1)) :
      RealScannerTree (rem + 1) memLen
  | stepNoAppendQuery {rem memLen : ℕ} (Q : MvPolynomial (Fin memLen) ℝ)
      (ltNext eqNext gtNext : RealScannerTree rem memLen) :
      RealScannerTree (rem + 1) memLen
  | stepAppendQuery {rem memLen : ℕ} (f : ℝ[X])
      (Q : MvPolynomial (Fin (memLen + 1)) ℝ)
      (ltNext eqNext gtNext : RealScannerTree rem (memLen + 1)) :
      RealScannerTree (rem + 1) memLen

/-- Deterministic algebraic scanner over $\mathbb{R}$ on inputs in $\mathbb{R}^N$. -/
abbrev RealAlgScanner (N : ℕ) : Type := RealScannerTree N 0

/-- Maximum memory register size reached along any branch of a `RealScannerTree`. -/
@[expose] def RealScannerTree.maxMem : ∀ {rem memLen : ℕ}, RealScannerTree rem memLen → ℕ
  | _, memLen, .done _ => memLen
  | _, _, .stepNoAppendNoQuery next => next.maxMem
  | _, _, .stepAppendNoQuery _ next => next.maxMem
  | _, _, .stepNoAppendQuery _ ltN eqN gtN => max ltN.maxMem (max eqN.maxMem gtN.maxMem)
  | _, _, .stepAppendQuery _ _ ltN eqN gtN => max ltN.maxMem (max eqN.maxMem gtN.maxMem)

@[simp]
theorem RealScannerTree.maxMem_done {memLen : ℕ} (acc : Bool) :
    (RealScannerTree.done acc : RealScannerTree 0 memLen).maxMem = memLen := rfl

@[simp]
theorem RealScannerTree.maxMem_stepNoAppendNoQuery {rem memLen : ℕ}
    (next : RealScannerTree rem memLen) :
    (RealScannerTree.stepNoAppendNoQuery next).maxMem = next.maxMem := rfl

@[simp]
theorem RealScannerTree.maxMem_stepAppendNoQuery {rem memLen : ℕ} (f : ℝ[X])
    (next : RealScannerTree rem (memLen + 1)) :
    (RealScannerTree.stepAppendNoQuery f next).maxMem = next.maxMem := rfl

@[simp]
theorem RealScannerTree.maxMem_stepNoAppendQuery {rem memLen : ℕ}
    (Q : MvPolynomial (Fin memLen) ℝ) (ltN eqN gtN : RealScannerTree rem memLen) :
    (RealScannerTree.stepNoAppendQuery Q ltN eqN gtN).maxMem =
      max ltN.maxMem (max eqN.maxMem gtN.maxMem) := rfl

@[simp]
theorem RealScannerTree.maxMem_stepAppendQuery {rem memLen : ℕ} (f : ℝ[X])
    (Q : MvPolynomial (Fin (memLen + 1)) ℝ) (ltN eqN gtN : RealScannerTree rem (memLen + 1)) :
    (RealScannerTree.stepAppendQuery f Q ltN eqN gtN).maxMem =
      max ltN.maxMem (max eqN.maxMem gtN.maxMem) := rfl

/-- Maximum number of tester queries performed along any branch of a `RealScannerTree`. -/
@[expose] def RealScannerTree.maxQueries : ∀ {rem memLen : ℕ}, RealScannerTree rem memLen → ℕ
  | _, _, .done _ => 0
  | _, _, .stepNoAppendNoQuery next => next.maxQueries
  | _, _, .stepAppendNoQuery _ next => next.maxQueries
  | _, _, .stepNoAppendQuery _ ltN eqN gtN =>
    1 + max ltN.maxQueries (max eqN.maxQueries gtN.maxQueries)
  | _, _, .stepAppendQuery _ _ ltN eqN gtN =>
    1 + max ltN.maxQueries (max eqN.maxQueries gtN.maxQueries)

@[simp]
theorem RealScannerTree.maxQueries_done {memLen : ℕ} (acc : Bool) :
    (RealScannerTree.done acc : RealScannerTree 0 memLen).maxQueries = 0 := rfl

@[simp]
theorem RealScannerTree.maxQueries_stepNoAppendNoQuery {rem memLen : ℕ}
    (next : RealScannerTree rem memLen) :
    (RealScannerTree.stepNoAppendNoQuery next).maxQueries = next.maxQueries := rfl

@[simp]
theorem RealScannerTree.maxQueries_stepAppendNoQuery {rem memLen : ℕ} (f : ℝ[X])
    (next : RealScannerTree rem (memLen + 1)) :
    (RealScannerTree.stepAppendNoQuery f next).maxQueries = next.maxQueries := rfl

@[simp]
theorem RealScannerTree.maxQueries_stepNoAppendQuery {rem memLen : ℕ}
    (Q : MvPolynomial (Fin memLen) ℝ) (ltN eqN gtN : RealScannerTree rem memLen) :
    (RealScannerTree.stepNoAppendQuery Q ltN eqN gtN).maxQueries =
      1 + max ltN.maxQueries (max eqN.maxQueries gtN.maxQueries) := rfl

@[simp]
theorem RealScannerTree.maxQueries_stepAppendQuery {rem memLen : ℕ} (f : ℝ[X])
    (Q : MvPolynomial (Fin (memLen + 1)) ℝ) (ltN eqN gtN : RealScannerTree rem (memLen + 1)) :
    (RealScannerTree.stepAppendQuery f Q ltN eqN gtN).maxQueries =
      1 + max ltN.maxQueries (max eqN.maxQueries gtN.maxQueries) := rfl

/-- Left-to-right execution of a `RealScannerTree` on remaining input `(Fin rem → ℝ)` and memory
`mem : Fin memLen → ℝ`. -/
@[expose] noncomputable def RealScannerTree.evalFrom :
    ∀ {rem memLen : ℕ}, RealScannerTree rem memLen → (Fin memLen → ℝ) → (Fin rem → ℝ) → Bool
  | 0, _, .done acc, _, _ => acc
  | _ + 1, _, .stepNoAppendNoQuery next, mem, α =>
    next.evalFrom mem (α ∘ Fin.succ)
  | _ + 1, _, .stepAppendNoQuery f next, mem, α =>
    next.evalFrom (Fin.snoc mem (f.eval (α 0))) (α ∘ Fin.succ)
  | _ + 1, _, .stepNoAppendQuery Q ltN eqN gtN, mem, α =>
    let qval := MvPolynomial.eval mem Q
    if qval < 0 then ltN.evalFrom mem (α ∘ Fin.succ)
    else if qval = 0 then eqN.evalFrom mem (α ∘ Fin.succ)
    else gtN.evalFrom mem (α ∘ Fin.succ)
  | _ + 1, _, .stepAppendQuery f Q ltN eqN gtN, mem, α =>
    let mem' := Fin.snoc mem (f.eval (α 0))
    let qval := MvPolynomial.eval mem' Q
    if qval < 0 then ltN.evalFrom mem' (α ∘ Fin.succ)
    else if qval = 0 then eqN.evalFrom mem' (α ∘ Fin.succ)
    else gtN.evalFrom mem' (α ∘ Fin.succ)

@[simp]
theorem RealScannerTree.evalFrom_done {memLen : ℕ} (acc : Bool) (mem : Fin memLen → ℝ)
    (α : Fin 0 → ℝ) :
    (RealScannerTree.done acc).evalFrom mem α = acc := rfl

@[simp]
theorem RealScannerTree.evalFrom_stepNoAppendNoQuery {rem memLen : ℕ}
    (next : RealScannerTree rem memLen) (mem : Fin memLen → ℝ) (α : Fin (rem + 1) → ℝ) :
    (RealScannerTree.stepNoAppendNoQuery next).evalFrom mem α =
      next.evalFrom mem (α ∘ Fin.succ) := rfl

@[simp]
theorem RealScannerTree.evalFrom_stepAppendNoQuery {rem memLen : ℕ} (f : ℝ[X])
    (next : RealScannerTree rem (memLen + 1)) (mem : Fin memLen → ℝ) (α : Fin (rem + 1) → ℝ) :
    (RealScannerTree.stepAppendNoQuery f next).evalFrom mem α =
      next.evalFrom (Fin.snoc mem (f.eval (α 0))) (α ∘ Fin.succ) := rfl

@[simp]
theorem RealScannerTree.evalFrom_stepNoAppendQuery {rem memLen : ℕ}
    (Q : MvPolynomial (Fin memLen) ℝ) (ltN eqN gtN : RealScannerTree rem memLen)
    (mem : Fin memLen → ℝ) (α : Fin (rem + 1) → ℝ) :
    (RealScannerTree.stepNoAppendQuery Q ltN eqN gtN).evalFrom mem α =
      let qval := MvPolynomial.eval mem Q
      if qval < 0 then ltN.evalFrom mem (α ∘ Fin.succ)
      else if qval = 0 then eqN.evalFrom mem (α ∘ Fin.succ)
      else gtN.evalFrom mem (α ∘ Fin.succ) := rfl

@[simp]
theorem RealScannerTree.evalFrom_stepAppendQuery {rem memLen : ℕ} (f : ℝ[X])
    (Q : MvPolynomial (Fin (memLen + 1)) ℝ) (ltN eqN gtN : RealScannerTree rem (memLen + 1))
    (mem : Fin memLen → ℝ) (α : Fin (rem + 1) → ℝ) :
    (RealScannerTree.stepAppendQuery f Q ltN eqN gtN).evalFrom mem α =
      let mem' := Fin.snoc mem (f.eval (α 0))
      let qval := MvPolynomial.eval mem' Q
      if qval < 0 then ltN.evalFrom mem' (α ∘ Fin.succ)
      else if qval = 0 then eqN.evalFrom mem' (α ∘ Fin.succ)
      else gtN.evalFrom mem' (α ∘ Fin.succ) := rfl

/-- Output of a deterministic real algebraic scanner on $\alpha \in \mathbb{R}^N$. -/
@[expose] noncomputable def RealAlgScanner.eval {N : ℕ} (A : RealAlgScanner N)
    (α : Fin N → ℝ) : Bool :=
  RealScannerTree.evalFrom A Fin.elim0 α

theorem RealAlgScanner.eval_eq_evalFrom_of_eq {N : ℕ} (A : RealAlgScanner N)
    (mem : Fin 0 → ℝ) (α : Fin N → ℝ) :
    A.eval α = A.evalFrom mem α := by
  have hmem : mem = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst hmem
  rfl

/-- Predicate that `A` is a deterministic $(\ell, t)$-scanner recognizing $S \subseteq \mathbb{R}^N$
(`main.tex:2178`). -/
@[expose] def IsLTRealScanner {N : ℕ} (A : RealAlgScanner N) (ℓ t : ℕ)
    (S : Set (Fin N → ℝ)) : Prop :=
  A.maxMem ≤ ℓ ∧ A.maxQueries ≤ t ∧ ∀ α : Fin N → ℝ, (A.eval α = true) ↔ α ∈ S

/-- **Probabilistic algebraic scanner** over $\mathbb{R}$ (`main.tex:2180-2182`). -/
structure RealProbScanner (N : ℕ) where
  /-- Number of deterministic scanners in the support. -/
  numScanners : ℕ
  /-- Deterministic scanners in the distribution. -/
  scanners : Fin numScanners → RealAlgScanner N
  /-- Probability weights. -/
  weights : Fin numScanners → ℝ
  /-- Strictly positive weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Weights sum to $1$. -/
  sum_weights : ∑ i, weights i = 1

/-- Predicate that `P` is an $(\ell, t)$-probabilistic scanner over $\mathbb{R}$ accepting
$S \subseteq \mathbb{R}^N$ with bounded error (`main.tex:2181`). -/
@[expose] def IsLTRealProbScanner {N : ℕ} (P : RealProbScanner N) (ℓ t : ℕ)
    (S : Set (Fin N → ℝ)) : Prop :=
  (∀ i, (P.scanners i).maxMem ≤ ℓ ∧ (P.scanners i).maxQueries ≤ t) ∧
  ∀ α : Fin N → ℝ, (2 : ℝ) / 3 ≤
    ∑ i : Fin P.numScanners,
      @ite _ ((P.scanners i).eval α = true ↔ α ∈ S) (Classical.propDecidable _) (P.weights i) 0

/-- Computation tree of a deterministic zero-test algebraic scanner over a field `F`
(Definition 7.1 for $\mathbb{C}$). -/
inductive ZeroTestScannerTree.{u} (F : Type u) [CommSemiring F] : ℕ → ℕ → Type u
  | done {memLen : ℕ} (accept : Bool) : ZeroTestScannerTree F 0 memLen
  | stepNoAppendNoQuery {rem memLen : ℕ}
      (next : ZeroTestScannerTree F rem memLen) :
      ZeroTestScannerTree F (rem + 1) memLen
  | stepAppendNoQuery {rem memLen : ℕ} (f : F[X])
      (next : ZeroTestScannerTree F rem (memLen + 1)) :
      ZeroTestScannerTree F (rem + 1) memLen
  | stepNoAppendQuery {rem memLen : ℕ} (Q : MvPolynomial (Fin memLen) F)
      (zeroNext nonzeroNext : ZeroTestScannerTree F rem memLen) :
      ZeroTestScannerTree F (rem + 1) memLen
  | stepAppendQuery {rem memLen : ℕ} (f : F[X])
      (Q : MvPolynomial (Fin (memLen + 1)) F)
      (zeroNext nonzeroNext : ZeroTestScannerTree F rem (memLen + 1)) :
      ZeroTestScannerTree F (rem + 1) memLen

/-- Deterministic zero-test algebraic scanner over `F`. -/
abbrev ZeroTestAlgScanner.{u} (F : Type u) [CommSemiring F] (N : ℕ) : Type u :=
  ZeroTestScannerTree F N 0

/-- Deterministic algebraic scanner over $\mathbb{C}$. -/
abbrev ComplexAlgScanner (N : ℕ) : Type := ZeroTestAlgScanner ℂ N

/-- Maximum memory register size of a `ZeroTestScannerTree`. -/
@[expose] def ZeroTestScannerTree.maxMem {F : Type*} [CommSemiring F] :
    ∀ {rem memLen : ℕ}, ZeroTestScannerTree F rem memLen → ℕ
  | _, memLen, .done _ => memLen
  | _, _, .stepNoAppendNoQuery next => next.maxMem
  | _, _, .stepAppendNoQuery _ next => next.maxMem
  | _, _, .stepNoAppendQuery _ zN nzN => max zN.maxMem nzN.maxMem
  | _, _, .stepAppendQuery _ _ zN nzN => max zN.maxMem nzN.maxMem

@[simp]
theorem ZeroTestScannerTree.maxMem_done {F : Type*} [CommSemiring F] {memLen : ℕ} (acc : Bool) :
    (ZeroTestScannerTree.done acc : ZeroTestScannerTree F 0 memLen).maxMem = memLen := rfl

@[simp]
theorem ZeroTestScannerTree.maxMem_stepNoAppendNoQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (next : ZeroTestScannerTree F rem memLen) :
    (ZeroTestScannerTree.stepNoAppendNoQuery next).maxMem = next.maxMem := rfl

@[simp]
theorem ZeroTestScannerTree.maxMem_stepAppendNoQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (f : F[X]) (next : ZeroTestScannerTree F rem (memLen + 1)) :
    (ZeroTestScannerTree.stepAppendNoQuery f next).maxMem = next.maxMem := rfl

@[simp]
theorem ZeroTestScannerTree.maxMem_stepNoAppendQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (Q : MvPolynomial (Fin memLen) F)
    (zN nzN : ZeroTestScannerTree F rem memLen) :
    (ZeroTestScannerTree.stepNoAppendQuery Q zN nzN).maxMem = max zN.maxMem nzN.maxMem := rfl

@[simp]
theorem ZeroTestScannerTree.maxMem_stepAppendQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (f : F[X]) (Q : MvPolynomial (Fin (memLen + 1)) F)
    (zN nzN : ZeroTestScannerTree F rem (memLen + 1)) :
    (ZeroTestScannerTree.stepAppendQuery f Q zN nzN).maxMem = max zN.maxMem nzN.maxMem := rfl

/-- Maximum number of queries along any branch of a `ZeroTestScannerTree`. -/
@[expose] def ZeroTestScannerTree.maxQueries {F : Type*} [CommSemiring F] :
    ∀ {rem memLen : ℕ}, ZeroTestScannerTree F rem memLen → ℕ
  | _, _, .done _ => 0
  | _, _, .stepNoAppendNoQuery next => next.maxQueries
  | _, _, .stepAppendNoQuery _ next => next.maxQueries
  | _, _, .stepNoAppendQuery _ zN nzN => 1 + max zN.maxQueries nzN.maxQueries
  | _, _, .stepAppendQuery _ _ zN nzN => 1 + max zN.maxQueries nzN.maxQueries

@[simp]
theorem ZeroTestScannerTree.maxQueries_done {F : Type*} [CommSemiring F] {memLen : ℕ}
    (acc : Bool) :
    (ZeroTestScannerTree.done acc : ZeroTestScannerTree F 0 memLen).maxQueries = 0 := rfl

@[simp]
theorem ZeroTestScannerTree.maxQueries_stepNoAppendNoQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (next : ZeroTestScannerTree F rem memLen) :
    (ZeroTestScannerTree.stepNoAppendNoQuery next).maxQueries = next.maxQueries := rfl

@[simp]
theorem ZeroTestScannerTree.maxQueries_stepAppendNoQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (f : F[X]) (next : ZeroTestScannerTree F rem (memLen + 1)) :
    (ZeroTestScannerTree.stepAppendNoQuery f next).maxQueries = next.maxQueries := rfl

@[simp]
theorem ZeroTestScannerTree.maxQueries_stepNoAppendQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (Q : MvPolynomial (Fin memLen) F)
    (zN nzN : ZeroTestScannerTree F rem memLen) :
    (ZeroTestScannerTree.stepNoAppendQuery Q zN nzN).maxQueries =
      1 + max zN.maxQueries nzN.maxQueries := rfl

@[simp]
theorem ZeroTestScannerTree.maxQueries_stepAppendQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (f : F[X]) (Q : MvPolynomial (Fin (memLen + 1)) F)
    (zN nzN : ZeroTestScannerTree F rem (memLen + 1)) :
    (ZeroTestScannerTree.stepAppendQuery f Q zN nzN).maxQueries =
      1 + max zN.maxQueries nzN.maxQueries := rfl

/-- Left-to-right execution of a `ZeroTestScannerTree`. -/
@[expose] noncomputable def ZeroTestScannerTree.evalFrom {F : Type*} [CommSemiring F] :
    ∀ {rem memLen : ℕ}, ZeroTestScannerTree F rem memLen → (Fin memLen → F) → (Fin rem → F) → Bool
  | 0, _, .done acc, _, _ => acc
  | _ + 1, _, .stepNoAppendNoQuery next, mem, α =>
    next.evalFrom mem (α ∘ Fin.succ)
  | _ + 1, _, .stepAppendNoQuery f next, mem, α =>
    next.evalFrom (Fin.snoc mem (f.eval (α 0))) (α ∘ Fin.succ)
  | _ + 1, _, .stepNoAppendQuery Q zN nzN, mem, α =>
    @ite _ (MvPolynomial.eval mem Q = 0) (Classical.propDecidable _)
      (zN.evalFrom mem (α ∘ Fin.succ)) (nzN.evalFrom mem (α ∘ Fin.succ))
  | _ + 1, _, .stepAppendQuery f Q zN nzN, mem, α =>
    let mem' := Fin.snoc mem (f.eval (α 0))
    @ite _ (MvPolynomial.eval mem' Q = 0) (Classical.propDecidable _)
      (zN.evalFrom mem' (α ∘ Fin.succ)) (nzN.evalFrom mem' (α ∘ Fin.succ))

@[simp]
theorem ZeroTestScannerTree.evalFrom_done {F : Type*} [CommSemiring F] {memLen : ℕ}
    (acc : Bool) (mem : Fin memLen → F) (α : Fin 0 → F) :
    (ZeroTestScannerTree.done acc).evalFrom mem α = acc := rfl

@[simp]
theorem ZeroTestScannerTree.evalFrom_stepNoAppendNoQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (next : ZeroTestScannerTree F rem memLen)
    (mem : Fin memLen → F) (α : Fin (rem + 1) → F) :
    (ZeroTestScannerTree.stepNoAppendNoQuery next).evalFrom mem α =
      next.evalFrom mem (α ∘ Fin.succ) := rfl

@[simp]
theorem ZeroTestScannerTree.evalFrom_stepAppendNoQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (f : F[X]) (next : ZeroTestScannerTree F rem (memLen + 1))
    (mem : Fin memLen → F) (α : Fin (rem + 1) → F) :
    (ZeroTestScannerTree.stepAppendNoQuery f next).evalFrom mem α =
      next.evalFrom (Fin.snoc mem (f.eval (α 0))) (α ∘ Fin.succ) := rfl

@[simp]
theorem ZeroTestScannerTree.evalFrom_stepNoAppendQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (Q : MvPolynomial (Fin memLen) F)
    (zN nzN : ZeroTestScannerTree F rem memLen)
    (mem : Fin memLen → F) (α : Fin (rem + 1) → F) :
    (ZeroTestScannerTree.stepNoAppendQuery Q zN nzN).evalFrom mem α =
      @ite _ (MvPolynomial.eval mem Q = 0) (Classical.propDecidable _)
        (zN.evalFrom mem (α ∘ Fin.succ)) (nzN.evalFrom mem (α ∘ Fin.succ)) := rfl

@[simp]
theorem ZeroTestScannerTree.evalFrom_stepAppendQuery {F : Type*} [CommSemiring F]
    {rem memLen : ℕ} (f : F[X]) (Q : MvPolynomial (Fin (memLen + 1)) F)
    (zN nzN : ZeroTestScannerTree F rem (memLen + 1))
    (mem : Fin memLen → F) (α : Fin (rem + 1) → F) :
    (ZeroTestScannerTree.stepAppendQuery f Q zN nzN).evalFrom mem α =
      let mem' := Fin.snoc mem (f.eval (α 0))
      @ite _ (MvPolynomial.eval mem' Q = 0) (Classical.propDecidable _)
        (zN.evalFrom mem' (α ∘ Fin.succ)) (nzN.evalFrom mem' (α ∘ Fin.succ)) := rfl

/-- Output of a deterministic zero-test algebraic scanner on $\alpha \in F^N$. -/
@[expose] noncomputable def ZeroTestAlgScanner.eval {F : Type*} [CommSemiring F] {N : ℕ}
    (A : ZeroTestAlgScanner F N) (α : Fin N → F) : Bool :=
  ZeroTestScannerTree.evalFrom A Fin.elim0 α

theorem ZeroTestAlgScanner.eval_eq_evalFrom_of_eq {F : Type*} [CommSemiring F] {N : ℕ}
    (A : ZeroTestAlgScanner F N) (mem : Fin 0 → F) (α : Fin N → F) :
    A.eval α = A.evalFrom mem α := by
  have hmem : mem = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst hmem
  rfl

/-- Probabilistic zero-test algebraic scanner over `F`. -/
structure ZeroTestProbScanner (F : Type*) [CommSemiring F] (N : ℕ) where
  /-- Number of deterministic scanners in the support. -/
  numScanners : ℕ
  /-- Deterministic scanners in the distribution. -/
  scanners : Fin numScanners → ZeroTestAlgScanner F N
  /-- Probability weights. -/
  weights : Fin numScanners → ℝ
  /-- Strictly positive weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Weights sum to $1$. -/
  sum_weights : ∑ i, weights i = 1

/-- Probabilistic algebraic scanner over $\mathbb{C}$. -/
abbrev ComplexProbScanner (N : ℕ) : Type := ZeroTestProbScanner ℂ N

/-- Predicate that `P` is an $(\ell, t)$-probabilistic scanner over `F` accepting $S \subseteq F^N$
with bounded error (`main.tex:2181`). -/
@[expose] def IsLTZeroTestProbScanner {F : Type*} [CommSemiring F] {N : ℕ}
    (P : ZeroTestProbScanner F N) (ℓ t : ℕ) (S : Set (Fin N → F)) : Prop :=
  (∀ i, (P.scanners i).maxMem ≤ ℓ ∧ (P.scanners i).maxQueries ≤ t) ∧
  ∀ α : Fin N → F, (2 : ℝ) / 3 ≤
    ∑ i : Fin P.numScanners,
      @ite _ ((P.scanners i).eval α = true ↔ α ∈ S) (Classical.propDecidable _) (P.weights i) 0

/-! ### Bounded-time BSS machines and BSS communication protocols (§8) -/

/-- Binary arithmetic operations `+, -, ×, /` of a bounded-time BSS machine
(Definition 8.1, `main.tex:2249`). -/
inductive BSSArithOp : Type
  | add
  | sub
  | mul
  | div
  deriving DecidableEq, Repr

/-- Evaluation of a `BSSArithOp` on real numbers. -/
@[expose] noncomputable def BSSArithOp.eval : BSSArithOp → ℝ → ℝ → ℝ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b

@[simp] theorem BSSArithOp.eval_add (a b : ℝ) : BSSArithOp.eval .add a b = a + b := rfl
@[simp] theorem BSSArithOp.eval_sub (a b : ℝ) : BSSArithOp.eval .sub a b = a - b := rfl
@[simp] theorem BSSArithOp.eval_mul (a b : ℝ) : BSSArithOp.eval .mul a b = a * b := rfl
@[simp] theorem BSSArithOp.eval_div (a b : ℝ) : BSSArithOp.eval .div a b = a / b := rfl

/-- Finite computation tree of a bounded-time BSS machine operating on `numRegs` real registers
(Definition 8.1, `main.tex:2245-2253`). -/
inductive BSSTree (numRegs : ℕ) : Type
  | output (reg : Fin numRegs) : BSSTree numRegs
  | compute (op : BSSArithOp) (dst src1 src2 : Fin numRegs) (next : BSSTree numRegs) :
      BSSTree numRegs
  | branch (reg : Fin numRegs) (ltChild eqChild gtChild : BSSTree numRegs) :
      BSSTree numRegs

/-- Execution of a `BSSTree` from a register state `regs : Fin numRegs → ℝ`. -/
@[expose] noncomputable def BSSTree.evalRegs {numRegs : ℕ} :
    BSSTree numRegs → (Fin numRegs → ℝ) → ℝ
  | .output reg, regs => regs reg
  | .compute op dst s1 s2 next, regs =>
    next.evalRegs (Function.update regs dst (op.eval (regs s1) (regs s2)))
  | .branch reg ltC eqC gtC, regs =>
    if regs reg < 0 then ltC.evalRegs regs
    else if regs reg = 0 then eqC.evalRegs regs
    else gtC.evalRegs regs

@[simp]
theorem BSSTree.evalRegs_output {numRegs : ℕ} (reg : Fin numRegs) (regs : Fin numRegs → ℝ) :
    (BSSTree.output reg).evalRegs regs = regs reg := rfl

@[simp]
theorem BSSTree.evalRegs_compute {numRegs : ℕ} (op : BSSArithOp) (dst s1 s2 : Fin numRegs)
    (next : BSSTree numRegs) (regs : Fin numRegs → ℝ) :
    (BSSTree.compute op dst s1 s2 next).evalRegs regs =
      next.evalRegs (Function.update regs dst (op.eval (regs s1) (regs s2))) := rfl

@[simp]
theorem BSSTree.evalRegs_branch {numRegs : ℕ} (reg : Fin numRegs)
    (ltC eqC gtC : BSSTree numRegs) (regs : Fin numRegs → ℝ) :
    (BSSTree.branch reg ltC eqC gtC).evalRegs regs =
      if regs reg < 0 then ltC.evalRegs regs
      else if regs reg = 0 then eqC.evalRegs regs
      else gtC.evalRegs regs := rfl

/-- Well-formedness predicate asserting that execution of a `BSSTree` on `regs` never divides by
zero (`main.tex:2249, 2263, 2503`). -/
@[expose] def BSSTree.noDivByZero {numRegs : ℕ} : BSSTree numRegs → (Fin numRegs → ℝ) → Prop
  | .output _, _ => True
  | .compute op dst s1 s2 next, regs =>
    (op = .div → regs s2 ≠ 0) ∧
      next.noDivByZero (Function.update regs dst (op.eval (regs s1) (regs s2)))
  | .branch reg ltC eqC gtC, regs =>
    if regs reg < 0 then ltC.noDivByZero regs
    else if regs reg = 0 then eqC.noDivByZero regs
    else gtC.noDivByZero regs

@[simp]
theorem BSSTree.noDivByZero_output {numRegs : ℕ} (reg : Fin numRegs) (regs : Fin numRegs → ℝ) :
    (BSSTree.output reg).noDivByZero regs = True := rfl

@[simp]
theorem BSSTree.noDivByZero_compute {numRegs : ℕ} (op : BSSArithOp) (dst s1 s2 : Fin numRegs)
    (next : BSSTree numRegs) (regs : Fin numRegs → ℝ) :
    (BSSTree.compute op dst s1 s2 next).noDivByZero regs =
      ((op = .div → regs s2 ≠ 0) ∧
        next.noDivByZero (Function.update regs dst (op.eval (regs s1) (regs s2)))) := rfl

@[simp]
theorem BSSTree.noDivByZero_branch {numRegs : ℕ} (reg : Fin numRegs)
    (ltC eqC gtC : BSSTree numRegs) (regs : Fin numRegs → ℝ) :
    (BSSTree.branch reg ltC eqC gtC).noDivByZero regs =
      (if regs reg < 0 then ltC.noDivByZero regs
       else if regs reg = 0 then eqC.noDivByZero regs
       else gtC.noDivByZero regs) := rfl

/-- **Bounded-time BSS machine** on `m` real inputs (Definition 8.1, `main.tex:2245-2253`), with `m`
input registers followed by `numAux` auxiliary registers initialized to fixed real constants. -/
structure BSSMachine (m : ℕ) where
  /-- Number of auxiliary constant-initialized registers. -/
  numAux : ℕ
  /-- Initial real constants in the auxiliary registers. -/
  initAux : Fin numAux → ℝ
  /-- Finite computation tree over all `m + numAux` registers. -/
  tree : BSSTree (m + numAux)

/-- Initial register configuration `(x_1, …, x_m, c_1, …, c_k)` of `M` on input `x ∈ ℝ^m`. -/
@[expose] def BSSMachine.initRegs {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ) :
    Fin (m + M.numAux) → ℝ :=
  Fin.append x M.initAux

@[simp]
theorem BSSMachine.initRegs_castAdd {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ) (i : Fin m) :
    M.initRegs x (Fin.castAdd M.numAux i) = x i :=
  Fin.append_left x M.initAux i

@[simp]
theorem BSSMachine.initRegs_natAdd {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ) (j : Fin M.numAux) :
    M.initRegs x (Fin.natAdd m j) = M.initAux j :=
  Fin.append_right x M.initAux j

/-- Output $M(x) \in \mathbb{R}$ of a bounded-time BSS machine on $x \in \mathbb{R}^m$. -/
@[expose] noncomputable def BSSMachine.eval {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ) : ℝ :=
  M.tree.evalRegs (M.initRegs x)

theorem BSSMachine.eval_eq_evalRegs_of_eq {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ)
    {regs : Fin (m + M.numAux) → ℝ} (h : M.initRegs x = regs) :
    M.eval x = M.tree.evalRegs regs := by
  rw [BSSMachine.eval, h]

/-- Predicate that `M` never divides by zero on input `x ∈ ℝ^m`. -/
@[expose] def BSSMachine.SafeAt {m : ℕ} (M : BSSMachine m) (x : Fin m → ℝ) : Prop :=
  M.tree.noDivByZero (M.initRegs x)

/-- Subtree at transcript prefix length `m` of a deterministic BSS communication protocol over
$\mathbb{R}$ (§8.3, `main.tex:2415-2416`). -/
inductive BSSProtocolTree (n : ℕ) : ℕ → Type
  | leaf {m : ℕ} (accept : Bool) : BSSProtocolTree n m
  | node {m : ℕ} (speaker : Party) (msg : BSSMachine n) (test : BSSMachine (m + 1))
      (ltChild eqChild gtChild : BSSProtocolTree n (m + 1)) :
      BSSProtocolTree n m

/-- Deterministic BSS communication protocol over $\mathbb{R}$ (with total no-division-by-zero
guarantee along realized computations). -/
@[expose] def BSSProtocolTree.cost {n : ℕ} : ∀ {m : ℕ}, BSSProtocolTree n m → ℕ
  | _, .leaf _ => 0
  | _, .node _ _ _ ltC eqC gtC => 1 + max ltC.cost (max eqC.cost gtC.cost)

@[simp]
theorem BSSProtocolTree.cost_leaf {n m : ℕ} (acc : Bool) :
    (BSSProtocolTree.leaf acc : BSSProtocolTree n m).cost = 0 := rfl

@[simp]
theorem BSSProtocolTree.cost_node {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) (ltC eqC gtC : BSSProtocolTree n (m + 1)) :
    (BSSProtocolTree.node sp msg test ltC eqC gtC).cost =
      1 + max ltC.cost (max eqC.cost gtC.cost) := rfl

/-- Execution of a `BSSProtocolTree` from transcript prefix `tr : Fin m → ℝ`. -/
@[expose] noncomputable def BSSProtocolTree.evalFrom {n : ℕ} :
    ∀ {m : ℕ}, BSSProtocolTree n m → (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → Bool
  | _, .leaf acc, _, _ => acc
  | _, .node sp msg test ltC eqC gtC, tr, u =>
    let h := match sp with
      | .alice => msg.eval u.1
      | .bob => msg.eval u.2
    let tr' := Fin.snoc tr h
    let tval := test.eval tr'
    if tval < 0 then ltC.evalFrom tr' u
    else if tval = 0 then eqC.evalFrom tr' u
    else gtC.evalFrom tr' u

@[simp]
theorem BSSProtocolTree.evalFrom_leaf {n m : ℕ} (acc : Bool) (tr : Fin m → ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.leaf acc).evalFrom tr u = acc := rfl

@[simp]
theorem BSSProtocolTree.evalFrom_node {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) (ltC eqC gtC : BSSProtocolTree n (m + 1))
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.node sp msg test ltC eqC gtC).evalFrom tr u =
      let h := match sp with
        | .alice => msg.eval u.1
        | .bob => msg.eval u.2
      let tr' := Fin.snoc tr h
      let tval := test.eval tr'
      if tval < 0 then ltC.evalFrom tr' u
      else if tval = 0 then eqC.evalFrom tr' u
      else gtC.evalFrom tr' u := rfl

/-- Safety predicate that along input `u`'s path from transcript prefix `tr`, neither the party's
message BSS machine nor the referee's testing BSS machine divides by zero (`main.tex:2249,
2503`). -/
@[expose] def BSSProtocolTree.SafeFrom {n : ℕ} :
    ∀ {m : ℕ}, BSSProtocolTree n m → (Fin m → ℝ) → (Fin n → ℝ) × (Fin n → ℝ) → Prop
  | _, .leaf _, _, _ => True
  | _, .node sp msg test ltC eqC gtC, tr, u =>
    let msgSafe := match sp with
      | .alice => msg.SafeAt u.1
      | .bob => msg.SafeAt u.2
    let h := match sp with
      | .alice => msg.eval u.1
      | .bob => msg.eval u.2
    let tr' := Fin.snoc tr h
    let tval := test.eval tr'
    msgSafe ∧ test.SafeAt tr' ∧
      (if tval < 0 then ltC.SafeFrom tr' u
       else if tval = 0 then eqC.SafeFrom tr' u
       else gtC.SafeFrom tr' u)

@[simp]
theorem BSSProtocolTree.SafeFrom_leaf {n m : ℕ} (acc : Bool) (tr : Fin m → ℝ)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.leaf acc).SafeFrom tr u = True := rfl

@[simp]
theorem BSSProtocolTree.SafeFrom_node {n m : ℕ} (sp : Party) (msg : BSSMachine n)
    (test : BSSMachine (m + 1)) (ltC eqC gtC : BSSProtocolTree n (m + 1))
    (tr : Fin m → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    (BSSProtocolTree.node sp msg test ltC eqC gtC).SafeFrom tr u =
      let msgSafe := match sp with
        | .alice => msg.SafeAt u.1
        | .bob => msg.SafeAt u.2
      let h := match sp with
        | .alice => msg.eval u.1
        | .bob => msg.eval u.2
      let tr' := Fin.snoc tr h
      let tval := test.eval tr'
      (msgSafe ∧ test.SafeAt tr' ∧
        (if tval < 0 then ltC.SafeFrom tr' u
         else if tval = 0 then eqC.SafeFrom tr' u
         else gtC.SafeFrom tr' u)) := rfl

/-- Well-formed deterministic BSS communication protocol over $\mathbb{R}$
(`main.tex:2415, 2503`). -/
structure BSSDetProtocol (n : ℕ) where
  /-- Outer communication tree with BSS message and testing machines. -/
  tree : BSSProtocolTree n 0
  /-- Division by zero does not occur on any input `(X, Y) ∈ ℝ^n × ℝ^n`. -/
  safe : ∀ u : (Fin n → ℝ) × (Fin n → ℝ), tree.SafeFrom Fin.elim0 u

/-- Cost of a deterministic BSS communication protocol. -/
@[expose] def BSSDetProtocol.cost {n : ℕ} (C : BSSDetProtocol n) : ℕ := C.tree.cost

/-- Output of a deterministic BSS communication protocol on `u ∈ ℝ^n × ℝ^n`. -/
@[expose] noncomputable def BSSDetProtocol.eval {n : ℕ} (C : BSSDetProtocol n)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : Bool :=
  C.tree.evalFrom Fin.elim0 u

theorem BSSDetProtocol.eval_eq_evalFrom_of_eq {n : ℕ} (C : BSSDetProtocol n)
    (tr : Fin 0 → ℝ) (u : (Fin n → ℝ) × (Fin n → ℝ)) :
    C.eval u = C.tree.evalFrom tr u := by
  have htr : tr = Fin.elim0 := funext fun i ↦ Fin.elim0 i
  subst htr
  rfl

/-- Recognition of `S ⊆ ℝ^n × ℝ^n` by a deterministic BSS communication protocol. -/
@[expose] def BSSDetProtocol.recognizes {n : ℕ} (C : BSSDetProtocol n)
    (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ u, (C.eval u = true) ↔ u ∈ S

/-- Deterministic BSS communication complexity over $\mathbb{R}$. -/
@[expose] noncomputable def bssDccReal {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : ℕ∞ :=
  ⨅ (C : BSSDetProtocol n) (_ : C.recognizes S), (C.cost : ℕ∞)

/-- **Probabilistic BSS communication protocol** over $\mathbb{R}$ (§8.3, `main.tex:2415, 2466`). -/
structure BSSProbProtocol (n : ℕ) where
  /-- Number of deterministic BSS protocols in the support. -/
  numProtocols : ℕ
  /-- Deterministic BSS protocols $C_1, \dots, C_N$. -/
  protocols : Fin numProtocols → BSSDetProtocol n
  /-- Probability weights. -/
  weights : Fin numProtocols → ℝ
  /-- Strictly positive weights. -/
  weights_pos : ∀ i, 0 < weights i
  /-- Weights sum to $1$. -/
  sum_weights : ∑ i, weights i = 1

/-- Worst-case cost of a probabilistic BSS communication protocol. -/
@[expose] def BSSProbProtocol.cost {n : ℕ} (P : BSSProbProtocol n) : ℕ :=
  Finset.univ.sup fun i ↦ (P.protocols i).cost

/-- Acceptance probability of a probabilistic BSS protocol on `u ∈ ℝ^n × ℝ^n`. -/
@[expose] noncomputable def BSSProbProtocol.acceptProb {n : ℕ} (P : BSSProbProtocol n)
    (u : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  ∑ i : Fin P.numProtocols, if (P.protocols i).eval u then P.weights i else 0

/-- Bounded-error recognition by a probabilistic BSS communication protocol. -/
@[expose] def BSSProbProtocol.recognizesBoundedError {n : ℕ} (P : BSSProbProtocol n)
    (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : Prop :=
  ∀ u, (2 : ℝ) / 3 ≤
    ∑ i : Fin P.numProtocols,
      @ite _ ((P.protocols i).eval u = true ↔ u ∈ S) (Classical.propDecidable _) (P.weights i) 0

/-- **BSS probabilistic communication complexity** over $\mathbb{R}$
(Theorem 8.6, `main.tex:2458`). -/
@[expose] noncomputable def bssPccReal {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) : ℕ∞ :=
  ⨅ (P : BSSProbProtocol n) (_ : P.recognizesBoundedError S), (P.cost : ℕ∞)

end Papers.arxiv_2609_17082
