module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krasimir Yordzhev, "On A. V. Anisimov's
   problem for finding a polynomial algorithm checking inclusion of context-free languages in
   group languages", arXiv:2602.18305 (v1), https://arxiv.org/abs/2602.18305, DOI:
   https://doi.org/10.2298/FIL2412157Y. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_18305.GraphRepresentation
public import PaperLib.Computability.ContextFree.GroupLanguage

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Inclusion of Context-Free Languages in Group Languages

Section 4 of Krasimir Yordzhev, *"On A. V. Anisimov's problem for finding a polynomial algorithm
checking inclusion of context-free languages in group languages"*, `arXiv:2602.18305v1`
(*Filomat* 38(12), 2024, pp. 4157–4166): group-evaluated label monoid $\mathcal{U}_G = G \times T$,
anti-involution $u'$, Theorem 4.1, powerset semiring $\mathcal{S}_{\mathcal{U}}$
and twisted product $\star$, Kleene walk sets $\mathcal{K}_{ij}^k$ (Proposition 4.2), sound
implications and equality forms of Theorem 4.3 (`(iv) → (iii) → (i)` and `(i) ↔ (ii)`),
Algorithm 4.4 with both set-theoretic semantics (`alg44Matrix`,
`algorithm44Accepts`) and computable finite-set implementation (`gLabelFinset`, `alg44Decide`),
and Theorem 4.5 operation counts.
-/

public section

namespace Papers.arxiv_2602_18305

open TauCeti RestrictedDyckMonoid
open scoped Pointwise

/-! ### Group-evaluated label monoid $\mathcal{U}_G = G \times T$ and anti-involution $u'$ -/

/-- The product monoid $\mathcal{U}_G = G \times \mathrm{RestrictedDyckMonoid}\ \mathcal{N}$. -/
abbrev GroupUMonoid (G 𝒩 : Type*) := G × RestrictedDyckMonoid 𝒩

/-- Constructor for elements $\langle g, \omega \rangle \in \mathcal{U}_G$. -/
@[expose] def mkUG {G 𝒩 : Type*} (g : G) (ω : RestrictedDyckMonoid 𝒩) : GroupUMonoid G 𝒩 := (g, ω)

theorem mkUG_def {G 𝒩 : Type*} (g : G) (ω : RestrictedDyckMonoid 𝒩) : mkUG g ω = (g, ω) := rfl
@[simp] theorem mkUG_one {G 𝒩 : Type*} [One G] : mkUG (1 : G) (1 : RestrictedDyckMonoid 𝒩) = 1 :=
  rfl
@[simp] theorem mkUG_mul {G 𝒩 : Type*} [Mul G] (g₁ g₂ : G) (ω₁ ω₂ : RestrictedDyckMonoid 𝒩) :
    mkUG g₁ ω₁ * mkUG g₂ ω₂ = mkUG (g₁ * g₂) (ω₁ * ω₂) := rfl
@[simp] theorem mkUG_inj {G 𝒩 : Type*} {g₁ g₂ : G} {ω₁ ω₂ : RestrictedDyckMonoid 𝒩} :
    mkUG g₁ ω₁ = mkUG g₂ ω₂ ↔ g₁ = g₂ ∧ ω₁ = ω₂ := by simp [mkUG]

/-- Evaluates a label $\langle \alpha, \omega \rangle \in \mathcal{U}$ into $\mathcal{U}_G$. -/
@[expose] def evalDiagramLabel {T G 𝒩 : Type*} [Monoid G] (val : T → G) (u : UMonoid T 𝒩) :
    GroupUMonoid G 𝒩 := ((u.1.toList.map val).prod, u.2)

theorem evalDiagramLabel_def {T G 𝒩 : Type*} [Monoid G] (val : T → G) (u : UMonoid T 𝒩) :
    evalDiagramLabel val u = ((u.1.toList.map val).prod, u.2) := rfl
@[simp] theorem evalDiagramLabel_mkU {T G 𝒩 : Type*} [Monoid G] (val : T → G)
    (α : List T) (ω : RestrictedDyckMonoid 𝒩) :
    evalDiagramLabel val (mkU α ω) = mkUG (α.map val).prod ω := rfl
@[simp] theorem evalDiagramLabel_one {T G 𝒩 : Type*} [Monoid G] (val : T → G) :
    evalDiagramLabel val (1 : UMonoid T 𝒩) = 1 := rfl
@[simp] theorem evalDiagramLabel_mul {T G 𝒩 : Type*} [Monoid G] (val : T → G) (u v : UMonoid T 𝒩) :
    evalDiagramLabel val (u * v) = evalDiagramLabel val u * evalDiagramLabel val v := by
  ext
  · change ((u.1 * v.1).toList.map val).prod =
      (u.1.toList.map val).prod * (v.1.toList.map val).prod
    rw [FreeMonoid.toList_mul, List.map_append, List.prod_append]
  · rfl

/-- `evalDiagramLabel val` as a monoid homomorphism $\mathcal{U} \to^* \mathcal{U}_G$. -/
def evalDiagramLabelHom {T G 𝒩 : Type*} [Monoid G] (val : T → G) :
    UMonoid T 𝒩 →* GroupUMonoid G 𝒩 where
  toFun := evalDiagramLabel val
  map_one' := evalDiagramLabel_one val
  map_mul' := evalDiagramLabel_mul val

/-- Group-evaluated transition diagram labeling $l_G : R \to \mathcal{U}_G$. -/
@[expose] def groupDiagramLabel {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T) :
    TauCeti.Assignment (DiagramArc g) (GroupUMonoid G g.NT) :=
  fun _ _ e => evalDiagramLabel val (diagramLabel g e)

@[simp] theorem groupDiagramLabel_apply {T G : Type*} [Monoid G] (val : T → G)
    (g : ContextFreeGrammar T) {u v : GraphVertex g.NT} (e : DiagramArc g u v) :
    groupDiagramLabel val g e = evalDiagramLabel val (diagramLabel g e) := rfl
theorem prodLabel_groupDiagramLabel_eq {T G : Type*} [Monoid G] (val : T → G)
    (g : ContextFreeGrammar T) {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) :
    ArrowWalk.prodLabel (groupDiagramLabel val g) π =
      evalDiagramLabel val (ArrowWalk.prodLabel (diagramLabel g) π) := by
  induction π with
  | nil => rfl
  | cons p e ih =>
    rw [ArrowWalk.prodLabel_cons, ArrowWalk.prodLabel_cons, ih]
    exact (evalDiagramLabel_mul val
      (ArrowWalk.prodLabel (diagramLabel g) p) (diagramLabel g e)).symm

/-- Anti-involution $u' = \langle \alpha', \omega' \rangle$ on $\mathcal{U} = \Sigma^* \times T$
(Section 4, `Yordzhev.tex:333–354`). -/
@[expose] def uMonoidRev {T 𝒩 : Type*} (inv : T → T) (u : UMonoid T 𝒩) : UMonoid T 𝒩 :=
  mkU (Language.wordInv inv u.1.toList) (rev u.2)

theorem uMonoidRev_def {T 𝒩 : Type*} (inv : T → T) (u : UMonoid T 𝒩) :
    uMonoidRev inv u = mkU (Language.wordInv inv u.1.toList) (rev u.2) := rfl

@[simp] theorem uMonoidRev_mkU {T 𝒩 : Type*} (inv : T → T)
    (α : List T) (ω : RestrictedDyckMonoid 𝒩) :
    uMonoidRev inv (mkU α ω) = mkU (Language.wordInv inv α) (rev ω) := rfl

@[simp] theorem uMonoidRev_one {T 𝒩 : Type*} (inv : T → T) :
    uMonoidRev inv (1 : UMonoid T 𝒩) = 1 := by
  simp [uMonoidRev_def, mkU_one]

@[simp] theorem uMonoidRev_mul {T 𝒩 : Type*} (inv : T → T) (u v : UMonoid T 𝒩) :
    uMonoidRev inv (u * v) = uMonoidRev inv v * uMonoidRev inv u := by
  simp only [uMonoidRev_def, Prod.fst_mul, Prod.snd_mul, FreeMonoid.toList_mul,
    Language.wordInv_append, rev_mul, mkU_mul]

@[simp] theorem uMonoidRev_uMonoidRev {T 𝒩 : Type*} {inv : T → T}
    (hinv : Function.Involutive inv) (u : UMonoid T 𝒩) :
    uMonoidRev inv (uMonoidRev inv u) = u := by
  ext
  · simp [uMonoidRev_def, mkU_def, Language.wordInv_wordInv inv hinv]
  · simp [uMonoidRev_def, mkU_def]

/-- Involutive anti-automorphism $u' = \langle \alpha', \omega' \rangle$ on $\mathcal{U}_G$. -/
@[expose] def uRev {G 𝒩 : Type*} [Inv G] (u : GroupUMonoid G 𝒩) : GroupUMonoid G 𝒩 :=
  (u.1⁻¹, rev u.2)

theorem uRev_def {G 𝒩 : Type*} [Inv G] (u : GroupUMonoid G 𝒩) : uRev u = (u.1⁻¹, rev u.2) := rfl
@[simp] theorem uRev_mkUG {G 𝒩 : Type*} [Inv G] (g : G) (ω : RestrictedDyckMonoid 𝒩) :
    uRev (mkUG g ω) = mkUG g⁻¹ (rev ω) := rfl
@[simp] theorem uRev_one {G 𝒩 : Type*} [Group G] : uRev (1 : GroupUMonoid G 𝒩) = 1 := by
  ext <;> simp [uRev]
@[simp] theorem uRev_mul {G 𝒩 : Type*} [Group G] (u v : GroupUMonoid G 𝒩) :
    uRev (u * v) = uRev v * uRev u := by
  ext
  · exact mul_inv_rev u.1 v.1
  · exact rev_mul u.2 v.2
@[simp] theorem uRev_uRev {G 𝒩 : Type*} [InvolutiveInv G] (u : GroupUMonoid G 𝒩) :
    uRev (uRev u) = u := by ext <;> simp [uRev]

theorem evalDiagramLabel_wordInv {T G 𝒩 : Type*} [Group G] {val : T → G} {inv : T → T}
    (hval : Language.IsSymmVal val inv) (α : List T) (ω : RestrictedDyckMonoid 𝒩) :
    evalDiagramLabel val (mkU (Language.wordInv inv α) (rev ω)) =
      uRev (evalDiagramLabel val (mkU α ω)) := by
  ext
  · exact hval.prod_wordInv α
  · rfl

theorem evalDiagramLabel_uMonoidRev {T G 𝒩 : Type*} [Group G] {val : T → G} {inv : T → T}
    (hval : Language.IsSymmVal val inv) (u : UMonoid T 𝒩) :
    evalDiagramLabel val (uMonoidRev inv u) = uRev (evalDiagramLabel val u) := by
  simpa [uMonoidRev_def, mkU_def] using evalDiagramLabel_wordInv hval u.1.toList u.2

/-- Key cancellation law used in Theorem 4.3 (`(iii) → (i)`): $w' v w = 1 \implies v w = w$. -/
theorem eq_right_of_uRev_mul_mul_eq_one {G 𝒩 : Type*} [Group G]
    {v w : GroupUMonoid G 𝒩} (h : uRev w * v * w = 1) : v * w = w := by
  ext
  · have hg : w.1⁻¹ * v.1 * w.1 = 1 := (Prod.mk.inj h).1
    have hmul : w.1⁻¹ * (v.1 * w.1) = 1 := by simpa [mul_assoc] using hg
    exact (inv_mul_eq_one.mp hmul).symm
  · exact eq_right_of_rev_mul_mul_eq_one (Prod.mk.inj h).2

/-- In $\mathcal{U}_G$, $y' y y = 1_{\mathcal{U}_G}$ implies $y = 1_{\mathcal{U}_G}$. -/
theorem eq_one_of_uRev_mul_mul_eq_one {G 𝒩 : Type*} [Group G]
    {y : GroupUMonoid G 𝒩} (h : uRev y * y * y = 1) : y = 1 := by
  have hyy : y * y = y := eq_right_of_uRev_mul_mul_eq_one h
  have hrev : uRev y * y = 1 := by
    calc uRev y * y = uRev y * (y * y) := by rw [hyy]
      _ = uRev y * y * y := (mul_assoc _ _ _).symm
      _ = 1 := h
  calc y = 1 * y := (one_mul y).symm
    _ = (uRev y * y) * y := by rw [hrev]
    _ = 1 := h

/-! ### Theorem 4.1: Walks with label $1_{\mathcal{U}_G}$ -/

/-- **Theorem 4.1**: $\alpha \in L(\Gamma, A) \cap \mathfrak{L}(G)$ iff there
is a walk $\pi$ in $H_\Gamma$ from $A$ to $Z$ with $l(\pi) = \langle \alpha, e \rangle$ and
$l_G(\pi) = 1_{\mathcal{U}_G}$. -/
theorem mem_languageAt_and_mem_groupLanguage_iff {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (A : g.NT) (α : List T) :
    α ∈ g.languageAt A ∧ α ∈ Language.groupLanguage val ↔
      ∃ π : ArrowWalk (DiagramArc g) (.some A) .none,
        ArrowWalk.prodLabel (diagramLabel g) π = mkU α 1 ∧
        ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 := by
  rw [mem_languageAt_iff_exists_walk hweak A α, Language.mem_groupLanguage]
  constructor
  · rintro ⟨⟨π, hπ⟩, hval⟩; refine ⟨π, hπ, ?_⟩
    rw [prodLabel_groupDiagramLabel_eq, hπ, evalDiagramLabel_mkU]; ext <;> [exact hval; rfl]
  · rintro ⟨π, hπ, hG⟩; refine ⟨⟨π, hπ⟩, ?_⟩
    rw [prodLabel_groupDiagramLabel_eq, hπ, evalDiagramLabel_mkU] at hG; exact (Prod.mk.inj hG).1

/-- Corollary of Theorem 4.1 for the start nonterminal $A_1 = \text{initial}$ of $\Gamma$. -/
theorem mem_language_and_mem_groupLanguage_iff {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (α : List T) :
    α ∈ g.language ∧ α ∈ Language.groupLanguage val ↔
      ∃ π : ArrowWalk (DiagramArc g) (.some g.initial) .none,
        ArrowWalk.prodLabel (diagramLabel g) π = mkU α 1 ∧
        ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 := by
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  exact mem_languageAt_and_mem_groupLanguage_iff hweak g.initial α

/-! ### Powerset semiring $\mathcal{S}_{\mathcal{U}} = (2^{\mathcal{U}_G}, \cup, \cdot, \emptyset,
\{1\})$ and twisted product $\star$ -/

theorem empty_mul {G 𝒩 : Type*} [Monoid G] (M : Set (GroupUMonoid G 𝒩)) :
    (∅ : Set (GroupUMonoid G 𝒩)) * M = ∅ := Set.empty_mul
theorem mul_empty {G 𝒩 : Type*} [Monoid G] (M : Set (GroupUMonoid G 𝒩)) :
    M * (∅ : Set (GroupUMonoid G 𝒩)) = ∅ := Set.mul_empty
theorem singleton_one_mul {G 𝒩 : Type*} [Monoid G] (M : Set (GroupUMonoid G 𝒩)) :
    ({1} : Set (GroupUMonoid G 𝒩)) * M = M := by
  ext x; simp
theorem mul_singleton_one {G 𝒩 : Type*} [Monoid G] (M : Set (GroupUMonoid G 𝒩)) :
    M * ({1} : Set (GroupUMonoid G 𝒩)) = M := by
  ext x; simp
theorem union_mul {G 𝒩 : Type*} [Monoid G] (M₁ M₂ M₃ : Set (GroupUMonoid G 𝒩)) :
    (M₁ ∪ M₂) * M₃ = M₁ * M₃ ∪ M₂ * M₃ := Set.union_mul
theorem mul_union {G 𝒩 : Type*} [Monoid G] (M₁ M₂ M₃ : Set (GroupUMonoid G 𝒩)) :
    M₁ * (M₂ ∪ M₃) = M₁ * M₂ ∪ M₁ * M₃ := Set.mul_union
theorem set_mul_assoc {G 𝒩 : Type*} [Monoid G] (M₁ M₂ M₃ : Set (GroupUMonoid G 𝒩)) :
    (M₁ * M₂) * M₃ = M₁ * (M₂ * M₃) := mul_assoc M₁ M₂ M₃

/-- Binary operation $M_1 \star M_2 = \{ w' v w \mid v \in M_1, w \in M_2 \}$
(Eq. (11)). -/
@[expose] def starMul {G 𝒩 : Type*} [Group G]
    (M₁ M₂ : Set (GroupUMonoid G 𝒩)) : Set (GroupUMonoid G 𝒩) := Set.twistedMul uRev M₁ M₂

theorem starMul_def {G 𝒩 : Type*} [Group G] (M₁ M₂ : Set (GroupUMonoid G 𝒩)) :
    starMul M₁ M₂ = Set.twistedMul uRev M₁ M₂ := rfl
@[simp] theorem mem_starMul {G 𝒩 : Type*} [Group G]
    (M₁ M₂ : Set (GroupUMonoid G 𝒩)) (x : GroupUMonoid G 𝒩) :
    x ∈ starMul M₁ M₂ ↔ ∃ v ∈ M₁, ∃ w ∈ M₂, x = uRev w * v * w := Set.mem_twistedMul uRev M₁ M₂ x
@[simp] theorem starMul_empty_left {G 𝒩 : Type*} [Group G] (M₂ : Set (GroupUMonoid G 𝒩)) :
    starMul (∅ : Set (GroupUMonoid G 𝒩)) M₂ = ∅ := Set.twistedMul_empty_left uRev M₂
@[simp] theorem starMul_empty_right {G 𝒩 : Type*} [Group G] (M₁ : Set (GroupUMonoid G 𝒩)) :
    starMul M₁ (∅ : Set (GroupUMonoid G 𝒩)) = ∅ := Set.twistedMul_empty_right uRev M₁
@[simp] theorem starMul_singleton_one_right {G 𝒩 : Type*} [Group G] (M₁ : Set (GroupUMonoid G 𝒩)) :
    starMul M₁ ({1} : Set (GroupUMonoid G 𝒩)) = M₁ := by ext x; simp
theorem starMul_mono {G 𝒩 : Type*} [Group G]
    {M₁ M₁' M₂ M₂' : Set (GroupUMonoid G 𝒩)} (h₁ : M₁ ⊆ M₁') (h₂ : M₂ ⊆ M₂') :
    starMul M₁ M₂ ⊆ starMul M₁' M₂' := Set.twistedMul_mono h₁ h₂

/-! ### Walk families $P_{ij}, \widehat{P_{ij}}, P_{iZ}, \widehat{P_{iZ}}, O_i$ and
$\Omega_3, \Omega_4, W_2$ -/

/-- The set $P_{uv}$ of all directed walks in $H_\Gamma$ from vertex `u` to `v`. -/
@[expose] def walksBetween {T : Type*} (g : ContextFreeGrammar T)
    (u v : GraphVertex g.NT) : Set (ArrowWalk (DiagramArc g) u v) := Set.univ
@[simp] theorem mem_walksBetween {T : Type*} (g : ContextFreeGrammar T) {u v : GraphVertex g.NT}
    (π : ArrowWalk (DiagramArc g) u v) : π ∈ walksBetween g u v := trivial
/-- The set $\widehat{P_{uv}}$ of simple directed walks in $H_\Gamma$ from `u` to `v`. -/
@[expose] def simpleWalksBetween {T : Type*} (g : ContextFreeGrammar T) (u v : GraphVertex g.NT) :
    Set (ArrowWalk (DiagramArc g) u v) := { π | π.IsPath }
@[simp] theorem mem_simpleWalksBetween {T : Type*} (g : ContextFreeGrammar T)
    {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) :
    π ∈ simpleWalksBetween g u v ↔ π.IsPath := Iff.rfl
/-- The set $P_{uZ}$ of all directed walks in $H_\Gamma$ from vertex `u` to the sink `Z`. -/
@[expose] def walksToSink {T : Type*} (g : ContextFreeGrammar T) (u : GraphVertex g.NT) :
    Set (ArrowWalk (DiagramArc g) u .none) := Set.univ
@[simp] theorem mem_walksToSink {T : Type*} (g : ContextFreeGrammar T) {u : GraphVertex g.NT}
    (π : ArrowWalk (DiagramArc g) u .none) : π ∈ walksToSink g u := trivial
/-- The set $\widehat{P_{uZ}}$ of simple directed walks in $H_\Gamma$ from `u` to `Z`. -/
@[expose] def simpleWalksToSink {T : Type*} (g : ContextFreeGrammar T) (u : GraphVertex g.NT) :
    Set (ArrowWalk (DiagramArc g) u .none) := { π | π.IsPath }
@[simp] theorem mem_simpleWalksToSink {T : Type*} (g : ContextFreeGrammar T)
    {u : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u .none) :
    π ∈ simpleWalksToSink g u ↔ π.IsPath := Iff.rfl
/-- The set $O_u$ of simple directed cycles in $H_\Gamma$ based at vertex `u`. -/
@[expose] def simpleCyclesAt {T : Type*} (g : ContextFreeGrammar T) (u : GraphVertex g.NT) :
    Set (ArrowWalk (DiagramArc g) u u) := { π | π.IsCycle }
@[simp] theorem mem_simpleCyclesAt {T : Type*} (g : ContextFreeGrammar T) {u : GraphVertex g.NT}
    (π : ArrowWalk (DiagramArc g) u u) : π ∈ simpleCyclesAt g u ↔ π.IsCycle := Iff.rfl

/-- $\Omega_3 = l_G(\widehat{P_{1Z}})$. -/
@[expose] def omega3 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) :
    Set (GroupUMonoid G g.NT) :=
  ArrowWalk.walkSetLabels (groupDiagramLabel val g) (simpleWalksToSink g (.some g.initial))
theorem omega3_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) :
    omega3 val g = ArrowWalk.walkSetLabels (groupDiagramLabel val g)
      (simpleWalksToSink g (.some g.initial)) := rfl
@[simp] theorem mem_omega3 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T)
    (x : GroupUMonoid G g.NT) : x ∈ omega3 val g ↔
      ∃ π : ArrowWalk (DiagramArc g) (.some g.initial) .none,
        π.IsPath ∧ ArrowWalk.prodLabel (groupDiagramLabel val g) π = x := Iff.rfl

/-- $\Omega_4 = \{ w' v w \mid \exists j,\ \exists \pi_1 \in P_{1j},\ v \in l_G(O_j),\
w \in l_G(\widehat{P_{jZ}}) \}$. -/
@[expose] def omega4 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) :
    Set (GroupUMonoid G g.NT) :=
  ⋃ (v : GraphVertex g.NT) (_ : (ArrowWalk.walkSetLabels (groupDiagramLabel val g)
      (walksBetween g (.some g.initial) v)).Nonempty),
    starMul (ArrowWalk.walkSetLabels (groupDiagramLabel val g) (simpleCyclesAt g v))
      (ArrowWalk.walkSetLabels (groupDiagramLabel val g) (simpleWalksToSink g v))
theorem omega4_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) :
    omega4 val g = ⋃ (v : GraphVertex g.NT) (_ : (ArrowWalk.walkSetLabels
        (groupDiagramLabel val g) (walksBetween g (.some g.initial) v)).Nonempty),
      starMul (ArrowWalk.walkSetLabels (groupDiagramLabel val g) (simpleCyclesAt g v))
        (ArrowWalk.walkSetLabels (groupDiagramLabel val g) (simpleWalksToSink g v)) := rfl

/-- $W_2 = \Omega_3 \cup \Omega_4 \in \mathcal{S}_{\mathcal{U}}$. -/
@[expose] def witnessW2 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) :
    Set (GroupUMonoid G g.NT) := omega3 val g ∪ omega4 val g
theorem witnessW2_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) :
    witnessW2 val g = omega3 val g ∪ omega4 val g := rfl
@[simp] theorem mem_witnessW2 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T)
    (x : GroupUMonoid G g.NT) : x ∈ witnessW2 val g ↔ x ∈ omega3 val g ∨ x ∈ omega4 val g := Iff.rfl

/-! ### Kleene walk sets $\mathcal{K}_{ij}^k$, Proposition 4.2, and $\Omega_5, \Omega_6, W_3$ -/

/-- Arc type of $H_\Gamma$ indexed by vertex equivalence `eV : GraphVertex g.NT ≃ Fin m`. -/
abbrev indexedDiagramArc {T : Type*} (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (i j : Fin m) : Type _ :=
  DiagramArc g (eV.symm i) (eV.symm j)
instance instFiniteIndexedDiagramArc {T : Type*} (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (i j : Fin m) : Finite (indexedDiagramArc g eV i j) :=
  instFiniteDiagramArc g (eV.symm i) (eV.symm j)

/-- Group-evaluated label assignment on `indexedDiagramArc g eV`. -/
@[expose] def indexedGroupDiagramLabel {T G : Type*} [Monoid G] (val : T → G)
    (g : ContextFreeGrammar T) {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    TauCeti.Assignment (indexedDiagramArc g eV) (GroupUMonoid G g.NT) :=
  fun _ _ e => groupDiagramLabel val g e
@[simp] theorem indexedGroupDiagramLabel_apply {T G : Type*} [Monoid G] (val : T → G)
    (g : ContextFreeGrammar T) {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    {i j : Fin m} (e : indexedDiagramArc g eV i j) :
    indexedGroupDiagramLabel val g eV e = groupDiagramLabel val g e := rfl

/-- Transport a walk in `H_Γ` along vertex indexing `eV : GraphVertex g.NT ≃ Fin m`. -/
@[expose] def mapWalkToFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {u : GraphVertex g.NT} :
    ∀ {v : GraphVertex g.NT}, ArrowWalk (DiagramArc g) u v →
      ArrowWalk (indexedDiagramArc g eV) (eV u) (eV v)
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil (eV u)
  | v, @Quiver.Path.cons _ .(_) _ w _ p e =>
    (mapWalkToFin eV p).cons
      (@Eq.ndrec _ v (fun y => DiagramArc g (eV.symm (eV w)) y)
        (@Eq.ndrec _ w (fun x => DiagramArc g x v) e (eV.symm (eV w)) (eV.symm_apply_apply w).symm)
        (eV.symm (eV v)) (eV.symm_apply_apply v).symm :
        indexedDiagramArc g eV (eV w) (eV v))
@[simp] theorem mapWalkToFin_nil {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (u : GraphVertex g.NT) :
    mapWalkToFin eV (ArrowWalk.nil u : ArrowWalk (DiagramArc g) u u) = ArrowWalk.nil (eV u) := rfl

/-- Transport a walk on `Fin m`-indexed vertices back to `DiagramArc g`. -/
@[expose] def mapWalkFromFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {i : Fin m} :
    ∀ {j : Fin m}, ArrowWalk (indexedDiagramArc g eV) i j →
      ArrowWalk (DiagramArc g) (eV.symm i) (eV.symm j)
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil (eV.symm i)
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (mapWalkFromFin eV p).cons e
@[simp] theorem mapWalkFromFin_nil {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (i : Fin m) :
    mapWalkFromFin eV (ArrowWalk.nil i : ArrowWalk (indexedDiagramArc g eV) i i) =
      ArrowWalk.nil (eV.symm i) := rfl

theorem length_mapWalkToFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {u : GraphVertex g.NT} :
    ∀ {v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v),
      (mapWalkToFin eV π).length = π.length
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p _ => congrArg (· + 1) (length_mapWalkToFin eV p)

theorem length_mapWalkFromFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {i : Fin m} :
    ∀ {j : Fin m} (π : ArrowWalk (indexedDiagramArc g eV) i j),
      (mapWalkFromFin eV π).length = π.length
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p _ => congrArg (· + 1) (length_mapWalkFromFin eV p)

theorem vertices_mapWalkToFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {u : GraphVertex g.NT} :
    ∀ {v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v),
      (mapWalkToFin eV π).vertices = π.vertices.map eV
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ x p e => by
    rw [mapWalkToFin, ArrowWalk.vertices_cons, ArrowWalk.vertices_cons,
      List.concat_eq_append, List.concat_eq_append, List.map_append,
      vertices_mapWalkToFin eV p]; rfl

theorem isPath_mapWalkToFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {u v : GraphVertex g.NT}
    {π : ArrowWalk (DiagramArc g) u v} (hπ : π.IsPath) : (mapWalkToFin eV π).IsPath := by
  rw [ArrowWalk.isPath_def, vertices_mapWalkToFin]
  exact ((ArrowWalk.isPath_def π).mp hπ).map eV.injective

theorem isCycle_mapWalkToFin {T : Type*} {g : ContextFreeGrammar T} {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) {u : GraphVertex g.NT}
    {c : ArrowWalk (DiagramArc g) u u} (hc : c.IsCycle) : (mapWalkToFin eV c).IsCycle := by
  rw [ArrowWalk.isCycle_def] at hc ⊢
  refine ⟨by rw [length_mapWalkToFin]; exact hc.1, ?_⟩
  rw [vertices_mapWalkToFin, ← List.map_tail]; exact hc.2.map eV.injective

theorem prodLabel_mapWalkToFin {T G : Type*} [Monoid G] (val : T → G)
    {g : ContextFreeGrammar T} {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {u : GraphVertex g.NT} :
    ∀ {v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v),
      ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) (mapWalkToFin eV π) =
        ArrowWalk.prodLabel (groupDiagramLabel val g) π
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ w x p e => by
    have heq : ∀ {u₁ v₁ : GraphVertex g.NT} (hu : w = u₁) (hv : x = v₁) (a : DiagramArc g w x),
        groupDiagramLabel val g (@Eq.ndrec _ x (fun y => DiagramArc g u₁ y)
          (@Eq.ndrec _ w (fun z => DiagramArc g z x) a u₁ hu) v₁ hv) =
          groupDiagramLabel val g a := by rintro u₁ v₁ rfl rfl _; rfl
    rw [mapWalkToFin, ArrowWalk.prodLabel_cons, ArrowWalk.prodLabel_cons,
      prodLabel_mapWalkToFin val eV p]
    congr 1; exact heq (eV.symm_apply_apply w).symm (eV.symm_apply_apply x).symm e

theorem prodLabel_mapWalkFromFin {T G : Type*} [Monoid G] (val : T → G)
    {g : ContextFreeGrammar T} {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {i : Fin m} :
    ∀ {j : Fin m} (π : ArrowWalk (indexedDiagramArc g eV) i j),
      ArrowWalk.prodLabel (groupDiagramLabel val g) (mapWalkFromFin eV π) =
        ArrowWalk.prodLabel (indexedGroupDiagramLabel val g eV) π
  | _, @Quiver.Path.nil _ .(_) _ => rfl
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => by
    rw [mapWalkFromFin, ArrowWalk.prodLabel_cons, ArrowWalk.prodLabel_cons,
      prodLabel_mapWalkFromFin val eV p]; rfl

/-- Kleene walk sets $\mathcal{K}_{ij}^k$ in $H_\Gamma$ (Section 4, Yordzhev.tex:421–434). -/
@[expose] def kleeneDiagramWalks {T : Type*} (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (k : ℕ) (i j : Fin m) :
    Set (ArrowWalk (indexedDiagramArc g eV) i j) :=
  ArrowWalk.kleeneWalks (indexedDiagramArc g eV) k i j
theorem kleeneDiagramWalks_def {T : Type*} (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (k : ℕ) (i j : Fin m) :
    kleeneDiagramWalks g eV k i j = ArrowWalk.kleeneWalks (indexedDiagramArc g eV) k i j := rfl

/-- **Proposition 4.2**: Every Kleene walk set $\mathcal{K}_{ij}^k$ is
finite. -/
theorem finite_kleeneDiagramWalks {T : Type*} (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (k : ℕ) (i j : Fin m) :
    (kleeneDiagramWalks g eV k i j).Finite :=
  ArrowWalk.finite_kleeneWalks (indexedDiagramArc g eV) k i j

/-- Label sets $g_{ij}^k = l_G(\mathcal{K}_{ij}^k) \in \mathcal{S}_{\mathcal{U}}$. -/
@[expose] def gLabel {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (k : ℕ) (i j : Fin m) : Set (GroupUMonoid G g.NT) :=
  ArrowWalk.walkSetLabels (indexedGroupDiagramLabel val g eV) (kleeneDiagramWalks g eV k i j)
theorem gLabel_def {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (k : ℕ) (i j : Fin m) :
    gLabel val g eV k i j = ArrowWalk.walkSetLabels (indexedGroupDiagramLabel val g eV)
      (kleeneDiagramWalks g eV k i j) := rfl
theorem gLabel_zero {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) (i j : Fin m) :
    gLabel val g eV 0 i j =
      Set.range (fun e : indexedDiagramArc g eV i j => indexedGroupDiagramLabel val g eV e) :=
  ArrowWalk.walkSetLabels_kleeneWalks_zero (indexedGroupDiagramLabel val g eV) i j
theorem gLabel_succ_of_lt {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {k : ℕ} (hk : k < m) (i j : Fin m) :
    gLabel val g eV (k + 1) i j =
      gLabel val g eV k i j ∪ (gLabel val g eV k i ⟨k, hk⟩ * gLabel val g eV k ⟨k, hk⟩ j) :=
  ArrowWalk.walkSetLabels_kleeneWalks_succ (indexedGroupDiagramLabel val g eV) hk i j

/-- $\Omega_5 = l_G(\mathcal{K}_{1,\,n+1}^{n+1}) = g_{1,\,n+1}^{n+1}$. -/
@[expose] def omega5 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) : Set (GroupUMonoid G g.NT) :=
  gLabel val g eV m (eV (.some g.initial)) (eV .none)
theorem omega5_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) :
    omega5 val g eV = gLabel val g eV m (eV (.some g.initial)) (eV .none) := rfl

/-- $\Omega_6 = \{ w' v w \mid \exists j,\ \exists \pi_1 \in \mathcal{K}_{1j}^{n+1},\
v \in g_{jj}^{n+1},\ w \in g_{j,\,n+1}^{n+1} \}$. -/
@[expose] def omega6 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) : Set (GroupUMonoid G g.NT) :=
  ⋃ (j : Fin m) (_ : (gLabel val g eV m (eV (.some g.initial)) j).Nonempty),
    starMul (gLabel val g eV m j j) (gLabel val g eV m j (eV .none))
theorem omega6_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) :
    omega6 val g eV = ⋃ (j : Fin m) (_ : (gLabel val g eV m (eV (.some g.initial)) j).Nonempty),
      starMul (gLabel val g eV m j j) (gLabel val g eV m j (eV .none)) := rfl

/-- $W_3 = \Omega_5 \cup \Omega_6 \in \mathcal{S}_{\mathcal{U}}$. -/
@[expose] def witnessW3 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) : Set (GroupUMonoid G g.NT) := omega5 val g eV ∪ omega6 val g eV
theorem witnessW3_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) :
    witnessW3 val g eV = omega5 val g eV ∪ omega6 val g eV := rfl
@[simp] theorem mem_witnessW3 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (x : GroupUMonoid G g.NT) :
    x ∈ witnessW3 val g eV ↔ x ∈ omega5 val g eV ∨ x ∈ omega6 val g eV := Iff.rfl

/-! ### Equations (9) and (10): Inclusions between
$(\Omega_3, \Omega_4, W_2)$ and $(\Omega_5, \Omega_6, W_3)$ -/

private lemma mem_gLabel_of_isPath {T G : Type*} [Monoid G] (val : T → G)
    {g : ContextFreeGrammar T} {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {u v : GraphVertex g.NT}
    {π : ArrowWalk (DiagramArc g) u v} (hπ : π.IsPath) (hpos : 0 < π.length) :
    ArrowWalk.prodLabel (groupDiagramLabel val g) π ∈ gLabel val g eV m (eV u) (eV v) :=
  ⟨mapWalkToFin eV π, ArrowWalk.isPath_mem_kleeneWalks (isPath_mapWalkToFin eV hπ)
    (by rw [length_mapWalkToFin]; exact hpos), prodLabel_mapWalkToFin val eV π⟩

private lemma mem_gLabel_of_isCycle {T G : Type*} [Monoid G] (val : T → G)
    {g : ContextFreeGrammar T} {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {u : GraphVertex g.NT}
    {c : ArrowWalk (DiagramArc g) u u} (hc : c.IsCycle) :
    ArrowWalk.prodLabel (groupDiagramLabel val g) c ∈ gLabel val g eV m (eV u) (eV u) :=
  ⟨mapWalkToFin eV c, ArrowWalk.isCycle_mem_kleeneWalks (isCycle_mapWalkToFin eV hc),
    prodLabel_mapWalkToFin val eV c⟩

/-- Equation (9), part 1: $\Omega_3 \subseteq \Omega_5$. -/
theorem omega3_subset_omega5 {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) : omega3 val g ⊆ omega5 val g eV := by
  rintro x ⟨π, hπ, rfl⟩; exact mem_gLabel_of_isPath val eV hπ (by cases π with | cons _ _ => simp)

/-- Equation (9), part 2: $\Omega_5 \subseteq l_G(P_{1Z})$. -/
theorem omega5_subset_walkSetLabels_walksToSink {T G : Type*} [Group G] (val : T → G)
    (g : ContextFreeGrammar T) {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    omega5 val g eV ⊆
      ArrowWalk.walkSetLabels (groupDiagramLabel val g) (walksToSink g (.some g.initial)) := by
  rintro x ⟨π, _, rfl⟩
  refine ⟨eV.symm_apply_apply (.some g.initial) ▸ eV.symm_apply_apply .none ▸
    mapWalkFromFin eV π, trivial, ?_⟩
  have heq : ∀ {u₁ v₁ u₂ v₂ : GraphVertex g.NT} (hu : u₁ = u₂) (hv : v₁ = v₂)
      (q : ArrowWalk (DiagramArc g) u₁ v₁),
      ArrowWalk.prodLabel (groupDiagramLabel val g) (hu ▸ hv ▸ q) =
        ArrowWalk.prodLabel (groupDiagramLabel val g) q := by rintro u₁ v₁ _ _ rfl rfl _; rfl
  exact (heq _ _ (mapWalkFromFin eV π)).trans (prodLabel_mapWalkFromFin val eV π)

private lemma exists_isPath_of_walk {T : Type*} {g : ContextFreeGrammar T}
    {u v : GraphVertex g.NT} (π : ArrowWalk (DiagramArc g) u v) :
    ∃ q : ArrowWalk (DiagramArc g) u v, q.IsPath :=
  let ⟨q, hq, _⟩ := ArrowWalk.exists_isPath_arrows_subset π
  ⟨q, hq⟩

private lemma exists_walk_to_nonterminal_of_isReduced {T : Type*} {g : ContextFreeGrammar T}
    (hweak : g.IsWeakCNF) (hg : g.IsReduced) (A : g.NT) :
    Nonempty (ArrowWalk (DiagramArc g) (Option.some g.initial) (Option.some A)) := by
  obtain ⟨s, hder, hmem⟩ := hg.2 A
  induction hder generalizing A with
  | refl =>
    simp only [List.mem_singleton, Symbol.nonterminal.injEq] at hmem
    subst hmem
    exact ⟨ArrowWalk.nil (Option.some g.initial)⟩
  | @tail b c _ hbc ih =>
    obtain ⟨r, hr, hrew⟩ := hbc
    obtain ⟨p, q, rfl, rfl⟩ := hrew.exists_parts
    simp only [List.mem_append] at hmem
    rcases hmem with (hmem | hmem) | hmem
    · exact ih A (by simp [hmem])
    · obtain ⟨πD⟩ := ih r.input (by simp)
      rcases hweak r hr with hout | ⟨a, hout⟩ | ⟨B, C, hout⟩
      · rw [hout] at hmem; cases hmem
      · rw [hout] at hmem; simp at hmem
      · rw [hout] at hmem
        simp only [List.mem_cons, Symbol.nonterminal.injEq, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact ⟨πD.cons (DiagramArc.binLeftArc r hr A C hout)⟩
        · obtain ⟨w, hw⟩ := hg.1 B
          obtain ⟨πB, _⟩ := derives_imp_exists_walk hweak hw
          exact ⟨((πD.cons (DiagramArc.binLeftArc r hr B A hout)).comp πB).cons
            (DiagramArc.binRightArc r hr B A hout)⟩
    · exact ih A (by simp [hmem])

private lemma vertices_cons_local {V : Type*} {Q : V → V → Type*} {s t x : V}
    (p : ArrowWalk Q s t) (e : Q t x) :
    @ArrowWalk.vertices V Q s x (@ArrowWalk.cons V Q s t x p e) =
      (@ArrowWalk.vertices V Q s t p).concat x :=
  rfl

private lemma vertices_nil_cons_comp_local {V : Type*} {Q : V → V → Type*} {x y t : V}
    (e : Q x y) (p : ArrowWalk Q y t) :
    @ArrowWalk.vertices V Q x t
        (@ArrowWalk.comp V Q x y t (@ArrowWalk.cons V Q x x y (@ArrowWalk.nil V Q x) e) p) =
      x :: @ArrowWalk.vertices V Q y t p := by
  induction p with
  | nil => rfl
  | cons q e' ih =>
    change @ArrowWalk.vertices V Q x _
        (@ArrowWalk.cons V Q x _ _
          (@ArrowWalk.comp V Q x y _ (@ArrowWalk.cons V Q x x y (@ArrowWalk.nil V Q x) e) q) e') =
      x :: @ArrowWalk.vertices V Q y _ (@ArrowWalk.cons V Q y _ _ q e')
    rw [vertices_cons_local, ih, vertices_cons_local, List.concat_cons]

private lemma start_mem_vertices_local {V : Type*} {Q : V → V → Type*} {s t : V}
    (p : ArrowWalk Q s t) : s ∈ @ArrowWalk.vertices V Q s t p := by
  induction p with
  | nil => rw [ArrowWalk.vertices_nil]; exact List.mem_singleton_self s
  | cons q e ih =>
    rw [vertices_cons_local, List.concat_eq_append]
    exact List.mem_append_left _ ih

private lemma length_nil_cons_comp_local {V : Type*} {Q : V → V → Type*}
    {x y t : V} (e : Q x y) (p : ArrowWalk Q y t) :
    0 < @ArrowWalk.length V Q x t
      (@ArrowWalk.comp V Q x y t (@ArrowWalk.cons V Q x x y (@ArrowWalk.nil V Q x) e) p) := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons q e' _ =>
    change 0 < (@ArrowWalk.length V Q x _
      (@ArrowWalk.comp V Q x y _ (@ArrowWalk.cons V Q x x y (@ArrowWalk.nil V Q x) e) q) + 1)
    omega

private lemma vertices_head_eq_local {V : Type*} (Q : V → V → Type*) :
    ∀ {s t : V} (p : ArrowWalk Q s t),
      ∃ tl : List V, @ArrowWalk.vertices V Q s t p = s :: tl
  | s, _, @Quiver.Path.nil _ .(_) _ => ⟨[], rfl⟩
  | s, _, @Quiver.Path.cons _ .(_) _ _ x q e =>
    let ⟨tl, hq⟩ := vertices_head_eq_local Q q
    ⟨tl.concat x, by rw [vertices_cons_local, hq, List.concat_cons]⟩

private lemma cycle_at_sink_mem_omega6 {T G : Type*} [Group G] (val : T → G)
    {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (c : ArrowWalk (DiagramArc g) Option.none Option.none) (hc : c.IsCycle) :
    ArrowWalk.prodLabel (groupDiagramLabel val g) c ∈ omega6 val g eV := by
  match c with
  | @Quiver.Path.nil _ .(_) _ =>
    exfalso
    have hpos := ((ArrowWalk.isCycle_def (ArrowWalk.nil (Option.none : GraphVertex g.NT))).mp hc).1
    simp at hpos
  | @Quiver.Path.cons _ .(_) _ u _ p e =>
    have hc_nodup : ((@ArrowWalk.vertices (GraphVertex g.NT) (DiagramArc g)
        Option.none Option.none (@ArrowWalk.cons (GraphVertex g.NT) (DiagramArc g)
          Option.none u Option.none p e)).tail).Nodup :=
      ((@ArrowWalk.isCycle_def (GraphVertex g.NT) (DiagramArc g) Option.none
        (@ArrowWalk.cons (GraphVertex g.NT) (DiagramArc g)
          Option.none u Option.none p e)).mp hc).2
    have hp_nodup : (@ArrowWalk.vertices (GraphVertex g.NT) (DiagramArc g)
        Option.none u p).Nodup := by
      obtain ⟨tl, hp_eq⟩ := vertices_head_eq_local (DiagramArc g) p
      have hc_nodup' : ((@ArrowWalk.vertices (GraphVertex g.NT) (DiagramArc g)
          Option.none Option.none (@ArrowWalk.cons (GraphVertex g.NT) (DiagramArc g)
            Option.none u Option.none p e)).tail).Nodup := hc_nodup
      rw [vertices_cons_local, hp_eq, List.concat_cons, List.tail_cons,
        List.concat_eq_append] at hc_nodup'
      rw [hp_eq]
      exact (List.perm_append_singleton Option.none tl).nodup_iff.mp hc_nodup'
    have harc_prop : ∃ A : g.NT, u = Option.some A ∧
        uRev (groupDiagramLabel val g e) * groupDiagramLabel val g e = 1 := by
      cases e with
      | termArc r hr a ha =>
        refine ⟨r.input, rfl, ?_⟩
        rw [groupDiagramLabel_apply, diagramLabel_termArc, evalDiagramLabel_mkU]
        simp
      | epsArc r hr h0 =>
        refine ⟨r.input, rfl, ?_⟩
        rw [groupDiagramLabel_apply, diagramLabel_epsArc, evalDiagramLabel_mkU]
        simp
    obtain ⟨A, rfl, he_inv⟩ := harc_prop
    let c' : ArrowWalk (DiagramArc g) (Option.some A) (Option.some A) :=
      ((ArrowWalk.nil (Option.some A)).cons e).comp p
    have hc' : c'.IsCycle := by
      rw [ArrowWalk.isCycle_def]
      refine ⟨length_nil_cons_comp_local e p, ?_⟩
      change ((@ArrowWalk.vertices (GraphVertex g.NT) (DiagramArc g)
        (Option.some A) (Option.some A)
        (@ArrowWalk.comp (GraphVertex g.NT) (DiagramArc g)
          (Option.some A) Option.none (Option.some A)
          (@ArrowWalk.cons (GraphVertex g.NT) (DiagramArc g)
            (Option.some A) (Option.some A) Option.none
            (@ArrowWalk.nil (GraphVertex g.NT) (DiagramArc g) (Option.some A)) e) p)).tail).Nodup
      rw [vertices_nil_cons_comp_local, List.tail_cons]
      exact hp_nodup
    have hne_init :
        (gLabel val g eV m (eV (Option.some g.initial)) (eV (Option.some A))).Nonempty := by
      by_cases hinit : g.initial = A
      · subst hinit
        exact ⟨_, mem_gLabel_of_isCycle val eV hc'⟩
      · obtain ⟨πA⟩ := exists_walk_to_nonterminal_of_isReduced hweak hg A
        obtain ⟨q, hq_path⟩ := exists_isPath_of_walk πA
        have hq_pos : 0 < q.length := by
          cases q with
          | nil => exact absurd (Option.some.inj rfl) hinit
          | cons _ _ => simp
        exact ⟨_, mem_gLabel_of_isPath val eV hq_path hq_pos⟩
    let wWalk : ArrowWalk (DiagramArc g) (Option.some A) Option.none :=
      (ArrowWalk.nil (Option.some A)).cons e
    have hw_path : wWalk.IsPath := by
      rw [ArrowWalk.isPath_def, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]
      simp
    have hw_mem : ArrowWalk.prodLabel (groupDiagramLabel val g) wWalk ∈
        gLabel val g eV m (eV (Option.some A)) (eV Option.none) :=
      mem_gLabel_of_isPath val eV hw_path (by simp [wWalk])
    have hc'_mem : ArrowWalk.prodLabel (groupDiagramLabel val g) c' ∈
        gLabel val g eV m (eV (Option.some A)) (eV (Option.some A)) :=
      mem_gLabel_of_isCycle val eV hc'
    rw [omega6_def, Set.mem_iUnion]
    refine ⟨eV (Option.some A), ?_⟩
    rw [Set.mem_iUnion]
    refine ⟨hne_init, ArrowWalk.prodLabel (groupDiagramLabel val g) c', hc'_mem,
      ArrowWalk.prodLabel (groupDiagramLabel val g) wWalk, hw_mem, ?_⟩
    have hprod_c' : ArrowWalk.prodLabel (groupDiagramLabel val g) c' =
        groupDiagramLabel val g e * ArrowWalk.prodLabel (groupDiagramLabel val g) p := by
      dsimp only [c']
      rw [ArrowWalk.prodLabel_comp, ArrowWalk.prodLabel_single]
    have hprod_w : ArrowWalk.prodLabel (groupDiagramLabel val g) wWalk =
        groupDiagramLabel val g e := by
      dsimp only [wWalk]
      rw [ArrowWalk.prodLabel_single]
    rw [hprod_c', hprod_w, ArrowWalk.prodLabel_cons]
    symm
    calc
      uRev (groupDiagramLabel val g e) *
          (groupDiagramLabel val g e * ArrowWalk.prodLabel (groupDiagramLabel val g) p) *
          groupDiagramLabel val g e
        = (uRev (groupDiagramLabel val g e) * groupDiagramLabel val g e) *
            (ArrowWalk.prodLabel (groupDiagramLabel val g) p *
              groupDiagramLabel val g e) := by
          simp only [mul_assoc]
      _ =
          ArrowWalk.prodLabel (groupDiagramLabel val g) p * groupDiagramLabel val g e := by
          rw [he_inv, one_mul]

/-- Equation (9), part 3: $\Omega_4 \subseteq \Omega_6$ for any reduced
weak-CNF grammar. -/
theorem omega4_subset_omega6 {T G : Type*} [Group G] (val : T → G)
    {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    omega4 val g ⊆ omega6 val g eV := by
  intro x hx4
  rw [omega4, Set.mem_iUnion] at hx4; rcases hx4 with ⟨v, hv⟩
  rw [Set.mem_iUnion] at hv; rcases hv with ⟨hne, hv⟩
  cases v with
  | some A =>
    rw [omega6, Set.mem_iUnion]; refine ⟨eV (Option.some A), ?_⟩; rw [Set.mem_iUnion]
    have hne' :
        (gLabel val g eV m (eV (Option.some g.initial)) (eV (Option.some A))).Nonempty := by
      rcases hne with ⟨_, ⟨π₁, _, rfl⟩⟩; obtain ⟨q, hq_path⟩ := exists_isPath_of_walk π₁
      by_cases hq0 : q.length = 0
      · cases q with
        | nil => obtain ⟨_, ⟨c, hc, rfl⟩, _, _, _⟩ := hv; exact ⟨_, mem_gLabel_of_isCycle val eV hc⟩
        | cons _ _ => simp at hq0
      · exact ⟨_, mem_gLabel_of_isPath val eV hq_path (Nat.pos_of_ne_zero hq0)⟩
    refine ⟨hne', Set.twistedMul_mono ?_ ?_ hv⟩
    · rintro y ⟨c, hc, rfl⟩; exact mem_gLabel_of_isCycle val eV hc
    · rintro y ⟨p₃, hp₃, rfl⟩
      exact mem_gLabel_of_isPath val eV hp₃ (by cases p₃ with | cons _ _ => simp)
  | none =>
    rcases hv with ⟨_, ⟨c, hc, rfl⟩, _, ⟨p₃, hp₃, rfl⟩, rfl⟩
    have hp₃_nil : p₃ = ArrowWalk.nil _ := by
      match p₃ with
      | @Quiver.Path.nil _ .(_) _ => rfl
      | @Quiver.Path.cons _ .(_) _ _ _ p₀ e₀ =>
        exfalso
        have hmem0 : (Option.none : GraphVertex g.NT) ∈ ArrowWalk.vertices p₀ :=
          start_mem_vertices_local p₀
        rw [mem_simpleWalksToSink, ArrowWalk.isPath_def, vertices_cons_local,
          List.concat_eq_append, List.nodup_append] at hp₃
        exact hp₃.2.2 Option.none hmem0 Option.none (List.mem_singleton.mpr rfl) rfl
    subst hp₃_nil; simp only [ArrowWalk.prodLabel_nil, uRev_one, one_mul, mul_one]
    exact cycle_at_sink_mem_omega6 val hweak hg eV c hc

/-- Equation (10): $W_2 \subseteq W_3$ for any reduced weak-CNF grammar
$\Gamma$. -/
theorem witnessW2_subset_witnessW3 {T G : Type*} [Group G] (val : T → G)
    {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    witnessW2 val g ⊆ witnessW3 val g eV :=
  Set.union_subset_union (omega3_subset_omega5 val g eV)
    (omega4_subset_omega6 val hweak hg eV)

/-! ### Theorem 4.3: Sound directions and equality forms -/

/-- Implication `(iv) → (iii)` of Theorem 4.3:
$W_3 \subseteq \{1_{\mathcal{U}_G}\} \implies W_2 \subseteq \{1_{\mathcal{U}_G}\}$. -/
theorem witnessW3_subset_one_imp_witnessW2_subset_one {T G : Type*} [Group G]
    (val : T → G) {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (hW3 : witnessW3 val g eV ⊆ {1}) : witnessW2 val g ⊆ {1} :=
  (witnessW2_subset_witnessW3 val hweak hg eV).trans hW3

/-- Exact-equality form of `(iv) → (iii)` in Theorem 4.3: $W_3 = \{1\}$ implies $W_2 = \{1\}$
for any reduced weak-CNF grammar. -/
theorem witnessW3_eq_one_imp_witnessW2_eq_one {T G : Type*} [Group G]
    (val : T → G) {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (hW3 : witnessW3 val g eV = {1}) : witnessW2 val g = {1} := by
  have hsub := witnessW3_subset_one_imp_witnessW2_subset_one val hweak hg eV hW3.subset
  refine Set.Subset.antisymm hsub ?_; rintro x (rfl : x = 1)
  obtain ⟨w, hw⟩ := hg.1 g.initial
  obtain ⟨π, _⟩ := derives_imp_exists_walk hweak hw
  obtain ⟨q, hq_path⟩ := exists_isPath_of_walk π
  have hmem : ArrowWalk.prodLabel (groupDiagramLabel val g) q ∈ witnessW2 val g :=
    Or.inl ⟨q, hq_path, rfl⟩
  exact (hsub hmem) ▸ hmem

/-- For any reduced weak-CNF grammar $\Gamma$, $l_G(P_{1Z})$ is nonempty. -/
theorem nonempty_walkSetLabels_walksToSink_of_isReduced {T G : Type*} [Group G]
    (val : T → G) {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced) :
    (ArrowWalk.walkSetLabels (groupDiagramLabel val g)
      (walksToSink g (.some g.initial))).Nonempty := by
  obtain ⟨w, hw⟩ := hg.1 g.initial; obtain ⟨π, _⟩ := derives_imp_exists_walk hweak hw
  exact ⟨ArrowWalk.prodLabel (groupDiagramLabel val g) π, π, trivial, rfl⟩

/-- Implication `(iii) → (i)` of Theorem 4.3:
$W_2 \subseteq \{1_{\mathcal{U}_G}\} \implies L(\Gamma, A_1) \subseteq \mathfrak{L}(G)$. -/
theorem witnessW2_subset_one_imp_languageAt_subset_groupLanguage {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF)
    (hW2 : witnessW2 val g ⊆ {1}) : g.languageAt g.initial ≤ Language.groupLanguage val := by
  have hwalk : ∀ (n : ℕ) (π : ArrowWalk (DiagramArc g) (.some g.initial) .none),
      π.length ≤ n → ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 := by
    intro n; induction n with
    | zero => intro π hlen; have h0 :=
      Nat.eq_zero_of_le_zero hlen; cases π with | cons _ _ => simp at h0
    | succ n ih =>
      intro π hlen
      rcases ArrowWalk.isPath_or_exists_cycle_decomp π with hpath | ⟨v, π₁, π₂, π₃, hπ₂, hπ₃, rfl⟩
      · exact hW2 (Or.inl ⟨π, hpath, rfl⟩)
      · have hπ₂_pos : 0 < π₂.arrows.length := by
          rw [ArrowWalk.length_arrows]; exact ((ArrowWalk.isCycle_def π₂).mp hπ₂).1
        have hmem4 : uRev (ArrowWalk.prodLabel (groupDiagramLabel val g) π₃) *
            ArrowWalk.prodLabel (groupDiagramLabel val g) π₂ *
            ArrowWalk.prodLabel (groupDiagramLabel val g) π₃ ∈ omega4 val g := by
          rw [omega4, Set.mem_iUnion]; refine ⟨v, ?_⟩; rw [Set.mem_iUnion]
          exact ⟨⟨_, ⟨π₁, trivial, rfl⟩⟩, ArrowWalk.prodLabel (groupDiagramLabel val g) π₂,
            ⟨π₂, hπ₂, rfl⟩, ArrowWalk.prodLabel (groupDiagramLabel val g) π₃, ⟨π₃, hπ₃, rfl⟩, rfl⟩
        have hcancel := eq_right_of_uRev_mul_mul_eq_one (hW2 (Or.inr hmem4))
        have hlen_sub : (π₁.comp π₃).length ≤ n := by
          simp only [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp,
            List.length_append] at hlen ⊢
          omega
        have hih := ih (π₁.comp π₃) hlen_sub
        rw [ArrowWalk.prodLabel_comp, ArrowWalk.prodLabel_comp, hcancel]
        rw [ArrowWalk.prodLabel_comp] at hih; exact hih
  intro α (hα : α ∈ g.languageAt g.initial)
  obtain ⟨π, hπ⟩ := (mem_languageAt_iff_exists_walk hweak g.initial α).mp hα
  exact ((mem_languageAt_and_mem_groupLanguage_iff hweak g.initial α).mpr
    ⟨π, hπ, hwalk π.length π le_rfl⟩).2

theorem witnessW2_eq_one_imp_languageAt_subset_groupLanguage {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hW2 : witnessW2 val g = {1}) :
    g.languageAt g.initial ≤ Language.groupLanguage val :=
  witnessW2_subset_one_imp_languageAt_subset_groupLanguage hweak hW2.subset

/-- Equivalence `(i) ↔ (ii)` of Theorem 4.3, recalling Theorem 2.1. -/
theorem theorem43_i_iff_ii {T G : Type*} [Group G]
    (g : ContextFreeGrammar T) [DecidableEq g.NT] (hg : g.IsReduced)
    (val : T → G) (inv : T → T) (hval : Language.IsSymmVal val inv) :
    g.languageAt g.initial ≤ Language.groupLanguage val ↔
      g.anisimovW1 inv
        ((max 2 (g.rules.sup (·.output.length))) ^ (g.rules.image ContextFreeRule.input).card)
        ((max 2 (g.rules.sup (·.output.length))) ^
          ((g.rules.image ContextFreeRule.input).card + 1)) ≤
        Language.groupLanguage val := by
  rw [← ContextFreeGrammar.language_eq_languageAt_initial]
  exact anisimov_subset_groupLanguage_iff g hg val inv hval

/-! ### Algorithm 4.4, Soundness `(iv) → (i)`, and Theorem 4.5 -/

/-- Matrix recurrence $M^{(k)}_{ij}$ computed in lines 1–6 of Algorithm 4.4. -/
@[expose] def alg44Matrix {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T) {m : ℕ}
    (eV : GraphVertex g.NT ≃ Fin m) : ℕ → Fin m → Fin m → Set (GroupUMonoid G g.NT)
  | 0, i, j => gLabel val g eV 0 i j
  | k + 1, i, j =>
    if hk : k < m then
      alg44Matrix val g eV k i j ∪
        (alg44Matrix val g eV k i ⟨k, hk⟩ * alg44Matrix val g eV k ⟨k, hk⟩ j)
    else alg44Matrix val g eV k i j

theorem alg44Matrix_eq_gLabel {T G : Type*} [Monoid G] (val : T → G) (g : ContextFreeGrammar T)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {k : ℕ} (hk : k ≤ m) (i j : Fin m) :
    alg44Matrix val g eV k i j = gLabel val g eV k i j := by
  induction k generalizing i j with
  | zero => rfl
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hk
    simp only [alg44Matrix, hlt, ↓reduceDIte, gLabel_succ_of_lt val g eV hlt i j,
      ih (Nat.le_of_lt hlt)]

/-- Acceptance condition of Algorithm 4.4 (`\label{alg1}`, lines 7–13) on $g_{ij}^{n+1}$. -/
@[expose] def algorithm44Accepts {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) : Prop :=
  let gM := gLabel val g eV m; let i₀ := eV (.some g.initial); let iZ := eV .none
  (gM i₀ iZ = ∅ ∨ gM i₀ iZ = {1}) ∧
    ∀ j : Fin m, (gM i₀ j).Nonempty → (gM j j).Nonempty → (gM j iZ).Nonempty →
      starMul (gM j j) (gM j iZ) = {1}

theorem algorithm44Accepts_def {T G : Type*} [Group G] (val : T → G) (g : ContextFreeGrammar T)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    algorithm44Accepts val g eV =
      ((gLabel val g eV m (eV (.some g.initial)) (eV .none) = ∅ ∨
        gLabel val g eV m (eV (.some g.initial)) (eV .none) = {1}) ∧
      ∀ j : Fin m,
        (gLabel val g eV m (eV (.some g.initial)) j).Nonempty →
        (gLabel val g eV m j j).Nonempty →
        (gLabel val g eV m j (eV .none)).Nonempty →
        starMul (gLabel val g eV m j j) (gLabel val g eV m j (eV .none)) = {1}) := rfl

theorem algorithm44Accepts_iff_witnessW3_subset_one {T G : Type*} [Group G]
    (val : T → G) (g : ContextFreeGrammar T) {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    algorithm44Accepts val g eV ↔ witnessW3 val g eV ⊆ {1} := by
  dsimp only [algorithm44Accepts, witnessW3, omega5, omega6]
  set gM := gLabel val g eV m; set i₀ := eV (.some g.initial); set iZ := eV .none
  constructor
  · rintro ⟨h5, h6⟩ x (hx5 | hx6)
    · rcases h5 with hemp | h1
      · rw [hemp] at hx5; cases hx5
      · rw [h1] at hx5; exact hx5
    · rw [Set.mem_iUnion] at hx6; rcases hx6 with ⟨j, hj⟩
      rw [Set.mem_iUnion] at hj; rcases hj with ⟨hne0, v, hv, w, hw, rfl⟩
      have hmem : uRev w * v * w ∈ starMul (gM j j) (gM j iZ) := ⟨v, hv, w, hw, rfl⟩
      rw [h6 j hne0 ⟨v, hv⟩ ⟨w, hw⟩] at hmem; exact hmem
  · intro hW3; refine ⟨?_, ?_⟩
    · by_cases hemp : gM i₀ iZ = ∅
      · exact Or.inl hemp
      · refine Or.inr (Set.Subset.antisymm (Set.Subset.trans Set.subset_union_left hW3) ?_)
        rintro x (rfl : x = 1); obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        exact (hW3 (Or.inl hy)) ▸ hy
    · intro j hne0 hnej hneZ; refine Set.Subset.antisymm ?_ ?_
      · intro x hx; refine hW3 (Or.inr ?_); rw [Set.mem_iUnion]; refine ⟨j, ?_⟩
        rw [Set.mem_iUnion]; exact ⟨hne0, hx⟩
      · rintro x (rfl : x = 1); obtain ⟨v, hv⟩ := hnej; obtain ⟨w, hw⟩ := hneZ
        have hmem : uRev w * v * w ∈ starMul (gM j j) (gM j iZ) := ⟨v, hv, w, hw, rfl⟩
        have hmemW3 : uRev w * v * w ∈ gM i₀ iZ ∪
            ⋃ j, ⋃ (_ : (gM i₀ j).Nonempty), starMul (gM j j) (gM j iZ) := by
          refine Or.inr ?_; rw [Set.mem_iUnion]; refine ⟨j, ?_⟩; rw [Set.mem_iUnion]; exact ⟨hne0,
            hmem⟩
        exact (hW3 hmemW3) ▸ hmem

/-- **Sufficient direction of Equation (8)**: if $l_G(P_{iZ}) \subseteq
\{1_{\mathcal{U}_G}\}$, then $L(\Gamma, A_i) \subseteq \mathfrak{L}(G)$ (in fact for any
weak-CNF grammar). -/
theorem walkSetLabels_walksToSink_subset_one_imp_languageAt_subset_groupLanguage
    {T G : Type*} [Group G] {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF)
    (A : g.NT)
    (hsub : ArrowWalk.walkSetLabels (groupDiagramLabel val g) (walksToSink g (.some A)) ⊆ {1}) :
    g.languageAt A ≤ Language.groupLanguage val := by
  intro α (hα : α ∈ g.languageAt A)
  obtain ⟨π, hπ⟩ := (mem_languageAt_iff_exists_walk hweak A α).mp hα
  have h1 : ArrowWalk.prodLabel (groupDiagramLabel val g) π = 1 :=
    hsub ⟨π, trivial, rfl⟩
  exact ((mem_languageAt_and_mem_groupLanguage_iff hweak A α).mpr ⟨π, hπ, h1⟩).2

/-- **Soundness of Algorithm 4.4** (`(iv) → (i)` of Theorem 4.3 and Theorem 4.5)
for reduced weak-CNF grammars. -/
theorem algorithm44_sound {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (hacc : algorithm44Accepts val g eV) :
    g.language ≤ Language.groupLanguage val := by
  rw [ContextFreeGrammar.language_eq_languageAt_initial]
  have hW3 := (algorithm44Accepts_iff_witnessW3_subset_one val g eV).mp hacc
  exact witnessW2_subset_one_imp_languageAt_subset_groupLanguage hweak
    (witnessW3_subset_one_imp_witnessW2_subset_one val hweak hg eV hW3)

theorem algorithm44_sound_of_isCNF {T G : Type*} [Group G]
    {val : T → G} {g : ContextFreeGrammar T} (hcnf : g.IsCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (hacc : algorithm44Accepts val g eV) :
    g.language ≤ Language.groupLanguage val :=
  algorithm44_sound hcnf.isWeakCNF hg eV hacc

private def castDiagramArc {T : Type*} {g : ContextFreeGrammar T}
    {u₁ v₁ u₂ v₂ : GraphVertex g.NT} (hu : u₁ = u₂) (hv : v₁ = v₂)
    (e : DiagramArc g u₁ v₁) : DiagramArc g u₂ v₂ :=
  hu ▸ hv ▸ e

private lemma indexedGroupDiagramLabel_castDiagramArc {T G : Type*} [Monoid G] (val : T → G)
    (g : ContextFreeGrammar T) {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {i j : Fin m}
    {u₁ v₁ : GraphVertex g.NT} (hu : u₁ = eV.symm i) (hv : v₁ = eV.symm j)
    (e : DiagramArc g u₁ v₁) :
    indexedGroupDiagramLabel val g eV (castDiagramArc hu hv e : indexedDiagramArc g eV i j) =
      groupDiagramLabel val g e := by
  subst hu; subst hv; rfl

/-- Computable single-arc label Finset for $g_{ij}^0 = l_G(\mathcal{K}_{ij}^0)$. -/
@[expose] def arcLabelFinset {T G : Type*} [Monoid G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (i j : Fin m) : Finset (GroupUMonoid G g.NT) :=
  g.rules.biUnion fun r =>
    match r.output with
    | [.terminal a] =>
      if eV (.some r.input) = i ∧ eV .none = j then {mkUG (val a) 1} else ∅
    | [] =>
      if eV (.some r.input) = i ∧ eV .none = j then {1} else ∅
    | [.nonterminal B, .nonterminal C] =>
      (if eV (.some r.input) = i ∧ eV (.some B) = j then {mkUG 1 (openGen C)} else ∅) ∪
      (if eV .none = i ∧ eV (.some C) = j then {mkUG 1 (closeGen C)} else ∅)
    | _ => ∅

private lemma mem_arcLabelFinset_of_arc {T G : Type*} [Monoid G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {i j : Fin m}
    {u v : GraphVertex g.NT} (hu : eV u = i) (hv : eV v = j) (e : DiagramArc g u v) :
    groupDiagramLabel val g e ∈ arcLabelFinset val g eV i j := by
  simp only [arcLabelFinset, Finset.mem_biUnion]
  cases e with
  | termArc r hr a ha =>
    refine ⟨r, hr, ?_⟩
    simp [ha, hu, hv]
  | epsArc r hr h0 =>
    refine ⟨r, hr, ?_⟩
    simp [h0, hu, hv]
  | binLeftArc r hr B C hBC =>
    refine ⟨r, hr, ?_⟩
    simp [hBC, hu, hv]
  | binRightArc r hr B C hBC =>
    refine ⟨r, hr, ?_⟩
    simp [hBC, hu, hv]

private lemma coe_arcLabelFinset {T G : Type*} [Monoid G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (i j : Fin m) :
    ((arcLabelFinset val g eV i j : Finset (GroupUMonoid G g.NT)) :
      Set (GroupUMonoid G g.NT)) = gLabel val g eV 0 i j := by
  rw [gLabel_zero]
  ext x
  simp only [Finset.mem_coe, Set.mem_range]
  constructor
  · intro hx
    simp only [arcLabelFinset, Finset.mem_biUnion] at hx
    rcases hx with ⟨r, hr, hrx⟩
    rcases h_out : r.output with _ | ⟨s₀, _ | ⟨s₁, _ | ⟨s₂, rest⟩⟩⟩
    · simp only [h_out] at hrx
      split_ifs at hrx with hij
      · rw [Finset.mem_singleton] at hrx
        have hi : .some r.input = eV.symm i := by rw [← hij.1, eV.symm_apply_apply]
        have hj : .none = eV.symm j := by rw [← hij.2, eV.symm_apply_apply]
        refine ⟨castDiagramArc hi hj (DiagramArc.epsArc r hr h_out), ?_⟩
        rw [indexedGroupDiagramLabel_castDiagramArc, hrx]
        simp
      · simp at hrx
    · cases s₀ with
      | terminal a =>
        simp only [h_out] at hrx
        split_ifs at hrx with hij
        · rw [Finset.mem_singleton] at hrx
          have hi : .some r.input = eV.symm i := by rw [← hij.1, eV.symm_apply_apply]
          have hj : .none = eV.symm j := by rw [← hij.2, eV.symm_apply_apply]
          refine ⟨castDiagramArc hi hj (DiagramArc.termArc r hr a h_out), ?_⟩
          rw [indexedGroupDiagramLabel_castDiagramArc, hrx]
          simp
        · simp at hrx
      | nonterminal B =>
        simp [h_out] at hrx
    · cases s₀ with
      | terminal _ => simp [h_out] at hrx
      | nonterminal B =>
        cases s₁ with
        | terminal _ => simp [h_out] at hrx
        | nonterminal C =>
          simp only [h_out, Finset.mem_union] at hrx
          rcases hrx with hrx | hrx
          · split_ifs at hrx with hij
            · rw [Finset.mem_singleton] at hrx
              have hi : .some r.input = eV.symm i := by rw [← hij.1, eV.symm_apply_apply]
              have hj : .some B = eV.symm j := by rw [← hij.2, eV.symm_apply_apply]
              refine ⟨castDiagramArc hi hj (DiagramArc.binLeftArc r hr B C h_out), ?_⟩
              rw [indexedGroupDiagramLabel_castDiagramArc, hrx]
              simp
            · simp at hrx
          · split_ifs at hrx with hij
            · rw [Finset.mem_singleton] at hrx
              have hi : .none = eV.symm i := by rw [← hij.1, eV.symm_apply_apply]
              have hj : .some C = eV.symm j := by rw [← hij.2, eV.symm_apply_apply]
              refine ⟨castDiagramArc hi hj (DiagramArc.binRightArc r hr B C h_out), ?_⟩
              rw [indexedGroupDiagramLabel_castDiagramArc, hrx]
              simp
            · simp at hrx
    · simp [h_out] at hrx
  · rintro ⟨e, rfl⟩
    exact mem_arcLabelFinset_of_arc val g eV (eV.apply_symm_apply i) (eV.apply_symm_apply j) e

/-- Computable finite-set product in the semiring $\mathcal{S}_{\mathcal{U}}$. -/
@[expose] def mulFinset {α : Type*} [Mul α] [DecidableEq α] (M₁ M₂ : Finset α) : Finset α :=
  M₁.biUnion fun x => M₂.image fun y => x * y

private lemma coe_mulFinset {α : Type*} [Mul α] [DecidableEq α] (M₁ M₂ : Finset α) :
    ((mulFinset M₁ M₂ : Finset α) : Set α) = (M₁ : Set α) * (M₂ : Set α) := by
  ext z
  simp only [Finset.mem_coe, mulFinset, Finset.mem_biUnion, Finset.mem_image, Set.mem_mul]

/-- Computable finite-set matrix step implementing lines 1–6 of Algorithm 4.4 when `G` has
decidable equality (equivalently decidable word problem). -/
@[expose] def gLabelFinset {T G : Type*} [Monoid G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    ℕ → Fin m → Fin m → Finset (GroupUMonoid G g.NT)
  | 0, i, j => arcLabelFinset val g eV i j
  | k + 1, i, j =>
    if hk : k < m then
      gLabelFinset val g eV k i j ∪
        mulFinset (gLabelFinset val g eV k i ⟨k, hk⟩) (gLabelFinset val g eV k ⟨k, hk⟩ j)
    else gLabelFinset val g eV k i j

theorem coe_gLabelFinset {T G : Type*} [Monoid G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) {k : ℕ} (hk : k ≤ m) (i j : Fin m) :
    ((gLabelFinset val g eV k i j : Finset (GroupUMonoid G g.NT)) :
      Set (GroupUMonoid G g.NT)) = gLabel val g eV k i j := by
  induction k generalizing i j with
  | zero => exact coe_arcLabelFinset val g eV i j
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hk
    have hk' : k ≤ m := Nat.le_of_lt hlt
    simp only [gLabelFinset, hlt, ↓reduceDIte, gLabel_succ_of_lt val g eV hlt i j,
      Finset.coe_union, coe_mulFinset, ih hk']

/-- Finite twisted product $M_1 \star M_2$ in $\mathcal{S}_{\mathcal{U}}$ implemented on
`Finset (GroupUMonoid G g.NT)` using the decidable word problem of $G$ and $T$. -/
@[expose] def starMulFinset {G 𝒩 : Type*} [Group G] [DecidableEq G] [DecidableEq 𝒩]
    (M₁ M₂ : Finset (GroupUMonoid G 𝒩)) : Finset (GroupUMonoid G 𝒩) :=
  M₁.biUnion fun v => M₂.image fun w => uRev w * v * w

private lemma coe_starMulFinset {G 𝒩 : Type*} [Group G] [DecidableEq G] [DecidableEq 𝒩]
    (M₁ M₂ : Finset (GroupUMonoid G 𝒩)) :
    ((starMulFinset M₁ M₂ : Finset (GroupUMonoid G 𝒩)) : Set (GroupUMonoid G 𝒩)) =
      starMul (M₁ : Set (GroupUMonoid G 𝒩)) (M₂ : Set (GroupUMonoid G 𝒩)) := by
  ext x
  simp only [Finset.mem_coe, starMulFinset, Finset.mem_biUnion, Finset.mem_image, mem_starMul]
  constructor
  · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, hw, rfl⟩
  · rintro ⟨v, hv, w, hw, rfl⟩; exact ⟨v, hv, w, hw, rfl⟩

/-- Boolean decision procedure for Algorithm 4.4 (`\label{alg1}`, lines 1–13) computed over
finite sets using decidable equality of `G` and `RestrictedDyckMonoid g.NT`. -/
@[expose] def alg44Decide {T G : Type*} [Group G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) : Bool :=
  let gM := gLabelFinset val g eV m
  let i₀ := eV (.some g.initial)
  let iZ := eV .none
  decide (gM i₀ iZ = ∅ ∨ gM i₀ iZ = {1}) &&
    decide (∀ j : Fin m,
      (gM i₀ j).Nonempty → (gM j j).Nonempty → (gM j iZ).Nonempty →
      starMulFinset (gM j j) (gM j iZ) = {1})

theorem alg44Decide_eq_true_iff {T G : Type*} [Group G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    alg44Decide val g eV = true ↔ algorithm44Accepts val g eV := by
  dsimp only [alg44Decide, algorithm44Accepts]
  have hcoe : ∀ i j : Fin m,
      ((gLabelFinset val g eV m i j : Finset (GroupUMonoid G g.NT)) :
        Set (GroupUMonoid G g.NT)) = gLabel val g eV m i j :=
    fun i j => coe_gLabelFinset val g eV le_rfl i j
  simp only [Bool.and_eq_true, decide_eq_true_eq, ← Finset.coe_inj, ← Finset.coe_nonempty,
    Finset.coe_empty, Finset.coe_singleton, coe_starMulFinset, hcoe]

/-- Decidability of `algorithm44Accepts` from decidable equality on `G` (equivalently decidable
word problem via `Language.decidableEqOfSurjectiveGroupLanguage`). -/
instance instDecidableAlgorithm44Accepts {T G : Type*} [Group G] [DecidableEq G]
    (val : T → G) (g : ContextFreeGrammar T) [DecidableEq g.NT]
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    Decidable (algorithm44Accepts val g eV) :=
  decidable_of_iff (alg44Decide val g eV = true) (alg44Decide_eq_true_iff val g eV)

/-- Soundness of the computable finite-set decision procedure `alg44Decide`. -/
theorem alg44Decide_sound {T G : Type*} [Group G] [DecidableEq G]
    {val : T → G} (g : ContextFreeGrammar T) [DecidableEq g.NT]
    (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (hacc : alg44Decide val g eV = true) :
    g.language ≤ Language.groupLanguage val :=
  algorithm44_sound hweak hg eV ((alg44Decide_eq_true_iff val g eV).mp hacc)

theorem vertex_card_eq_nt_card_succ {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) : m = Fintype.card g.NT + 1 := by
  have hcard := Fintype.card_congr eV
  simp only [Fintype.card_option, Fintype.card_fin] at hcard; exact hcard.symm

/-- **Theorem 4.5, $\cup$ and $\cdot$ operation count**: $(n + 1)^3 = O(n^3)$
iterations in lines 2–6. -/
theorem algorithm44_union_mul_ops_count {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    Fintype.card (Fin m × Fin m × Fin m) = (Fintype.card g.NT + 1) ^ 3 := by
  simp only [Fintype.card_prod, Fintype.card_fin, vertex_card_eq_nt_card_succ g eV]
  rw [pow_succ, pow_two, mul_assoc]

theorem algorithm44_union_mul_ops_le {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (S : Finset (Fin m × Fin m × Fin m)) : S.card ≤ (Fintype.card g.NT + 1) ^ 3 :=
  (Finset.card_le_univ S).trans_eq (algorithm44_union_mul_ops_count g eV)

/-- **Theorem 4.5, $\star$ operation count**: at most $n + 1 \le (n + 1)^2 =
O(n^2)$ iterations in lines 9–13. -/
theorem algorithm44_starMul_ops_count {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) :
    Fintype.card (Fin m) = Fintype.card g.NT + 1 ∧
      Fintype.card (Fin m) ≤ (Fintype.card g.NT + 1) ^ 2 := by
  have hm : Fintype.card (Fin m) = Fintype.card g.NT + 1 := by
    rw [Fintype.card_fin, vertex_card_eq_nt_card_succ g eV]
  refine ⟨hm, ?_⟩; rw [hm, pow_two]; exact Nat.le_mul_self _

theorem algorithm44_starMul_ops_le {T : Type*} (g : ContextFreeGrammar T)
    [Fintype g.NT] {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (S : Finset (Fin m)) :
    S.card ≤ (Fintype.card g.NT + 1) ^ 2 :=
  (Finset.card_le_univ S).trans (algorithm44_starMul_ops_count g eV).2

/-- Combined valid conclusion of **Theorem 4.5**: soundness when Algorithm 4.4
accepts together with the $(n + 1)^3$ `∪`/`⋅` and $(n + 1) \le (n + 1)^2$ `⋆` counts. -/
theorem theorem45_soundness_and_ops {T G : Type*} [Group G]
    {val : T → G} (g : ContextFreeGrammar T) [Fintype g.NT] (hcnf : g.IsCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m) (hacc : algorithm44Accepts val g eV) :
    g.language ≤ Language.groupLanguage val ∧
      Fintype.card (Fin m × Fin m × Fin m) = (Fintype.card g.NT + 1) ^ 3 ∧
      Fintype.card (Fin m) ≤ (Fintype.card g.NT + 1) ^ 2 :=
  ⟨algorithm44_sound_of_isCNF hcnf hg eV hacc,
   algorithm44_union_mul_ops_count g eV,
   (algorithm44_starMul_ops_count g eV).2⟩

/-- Unconditional soundness chain `(iv) → (iii) → (i)` of Theorem 4.3:
`W_3 = {1} → W_2 = {1} → L(Γ, A_1) ≤ 𝔏(G)`. -/
theorem theorem43_sound_chain {T G : Type*} [Group G]
    (val : T → G) {g : ContextFreeGrammar T} (hweak : g.IsWeakCNF) (hg : g.IsReduced)
    {m : ℕ} (eV : GraphVertex g.NT ≃ Fin m)
    (hW3 : witnessW3 val g eV = {1}) :
    witnessW2 val g = {1} ∧ g.languageAt g.initial ≤ Language.groupLanguage val := by
  have hW2 := witnessW3_eq_one_imp_witnessW2_eq_one val hweak hg eV hW3
  exact ⟨hW2, witnessW2_eq_one_imp_languageAt_subset_groupLanguage hweak hW2⟩

/-! ### Non-vacuity witness for Section 4 soundness and Algorithm 4.4 -/

/-- Minimal single-rule strict-CNF witness grammar $S \to x_0$ over `Fin 2 ⊕ Fin 2` used in
`section4_soundness_nonvacuous`. -/
@[expose, reducible] def section4WitnessGrammar : ContextFreeGrammar (Fin 2 ⊕ Fin 2) where
  NT := Fin 1
  initial := 0
  rules := { ⟨0, [.terminal (.inl 0)]⟩ }

private def zmod2SymmVal : Fin 2 ⊕ Fin 2 → Multiplicative (ZMod 2)
  | .inl 0 => 1
  | .inr 0 => 1
  | .inl 1 => Multiplicative.ofAdd 1
  | .inr 1 => Multiplicative.ofAdd 1

/-- **Non-vacuity witness for Theorem 4.3, Algorithm 4.4, and Theorem 4.5**: on the reduced
strict-CNF grammar $S \to x_0$ and the nontrivial group `Multiplicative (ZMod 2)` generated by
symmetric alphabet `Fin 2 ⊕ Fin 2` (`Sum.swap`), all standing hypotheses hold,
`algorithm44Accepts` holds, $W_2 = W_3 = \{1\}$, and
$L(\Gamma) \subseteq \mathfrak{L}(\mathbb{Z}/2\mathbb{Z})$. Note that `|g.NT| = 1` is
mathematically forced for any reduced CNF grammar accepted by Algorithm 4.4 (as proved in
`Refutation.lean`). -/
theorem section4_soundness_nonvacuous :
    ∃ (g : ContextFreeGrammar (Fin 2 ⊕ Fin 2))
      (val : Fin 2 ⊕ Fin 2 → Multiplicative (ZMod 2))
      (inv : Fin 2 ⊕ Fin 2 → Fin 2 ⊕ Fin 2) (m : ℕ) (eV : GraphVertex g.NT ≃ Fin m),
      g.IsCNF ∧ g.IsReduced ∧ Function.Involutive inv ∧ (∀ a, inv a ≠ a) ∧
      Subgroup.closure (Set.range val) = ⊤ ∧ Language.IsSymmVal val inv ∧
      algorithm44Accepts val g eV ∧ witnessW3 val g eV = {1} ∧ witnessW2 val g = {1} ∧
      g.language ≤ Language.groupLanguage val := by
  have hcnf : section4WitnessGrammar.IsCNF := by
    intro r hr; dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr
    subst hr; exact Or.inl ⟨.inl 0, rfl⟩
  have hred : section4WitnessGrammar.IsReduced := by
    have hr : (⟨0, [.terminal (.inl 0)]⟩ : ContextFreeRule (Fin 2 ⊕ Fin 2) (Fin 1)) ∈
        section4WitnessGrammar.rules := Finset.mem_singleton.mpr rfl
    refine ⟨fun A => ?_, fun A => ?_⟩
    · fin_cases A; exact ⟨[.inl 0], ContextFreeGrammar.mem_languageAt_of_terminal_rule hr⟩
    · fin_cases A; exact ContextFreeGrammar.isReachable_initial section4WitnessGrammar
  have hne_inv : ∀ a : Fin 2 ⊕ Fin 2, Sum.swap a ≠ a := by decide
  have hsymm : Language.IsSymmVal zmod2SymmVal Sum.swap := by
    intro a; rcases a with i | i <;> fin_cases i
    · simp [zmod2SymmVal]
    · simp only [zmod2SymmVal, Sum.swap_inl, ← ofAdd_add]; exact ofAdd_eq_one.mpr (by decide)
    · simp [zmod2SymmVal]
    · simp only [zmod2SymmVal, Sum.swap_inr, ← ofAdd_add]; exact ofAdd_eq_one.mpr (by decide)
  have hgen : Subgroup.closure (Set.range zmod2SymmVal) = ⊤ := by
    rw [eq_top_iff]; intro x _
    obtain ⟨y, rfl⟩ := Multiplicative.ofAdd.surjective x
    fin_cases y
    · exact Subgroup.subset_closure ⟨.inl 0, rfl⟩
    · exact Subgroup.subset_closure ⟨.inl 1, rfl⟩
  let eV : GraphVertex (Fin 1) ≃ Fin 2 :=
    { toFun := fun v => match v with | .some _ => 0 | .none => 1
      invFun := fun i => if i = 0 then .some 0 else .none
      left_inv := fun v => by cases v with | some a => fin_cases a; rfl | none => rfl
      right_inv := fun i => by fin_cases i <;> rfl }
  have harc : ∀ {u v : GraphVertex (Fin 1)},
      DiagramArc section4WitnessGrammar u v → u = .some 0 ∧ v = .none := by
    intro u v e
    rcases e with ⟨r, hr, _, _⟩ | ⟨r, hr, _⟩ | ⟨r, hr, _, _, hBC⟩ | ⟨r, hr, _, _, hBC⟩
    · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
      exact ⟨rfl, rfl⟩
    · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
      exact ⟨rfl, rfl⟩
    · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
      cases hBC
    · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
      cases hBC
  have hwalk_nonnil : ∀ {u v : GraphVertex (Fin 1)}
      (π : ArrowWalk (DiagramArc section4WitnessGrammar) u v),
      0 < @ArrowWalk.length _ (DiagramArc section4WitnessGrammar) u v π →
      u = .some 0 ∧ v = .none := by
    intro u v π hpos
    induction π with
    | nil => simp at hpos
    | @cons w z p e ih =>
      obtain ⟨hw, hz⟩ := harc e
      cases p with
      | nil => exact ⟨hw, hz⟩
      | cons _ _ => exact ⟨(ih (by simp)).1, hz⟩
  have hwalk_prod : ∀ {u v : GraphVertex (Fin 1)}
      (π : ArrowWalk (DiagramArc section4WitnessGrammar) u v),
      ArrowWalk.prodLabel (groupDiagramLabel zmod2SymmVal section4WitnessGrammar) π = 1 := by
    have harc_lbl : ∀ {u v : GraphVertex (Fin 1)}
        (e : DiagramArc section4WitnessGrammar u v),
        groupDiagramLabel zmod2SymmVal section4WitnessGrammar e = 1 := by
      intro u v e
      rcases e with ⟨r, hr, a, ha⟩ | ⟨r, hr, h0⟩ | ⟨r, hr, _, _, hBC⟩ | ⟨r, hr, _, _, hBC⟩
      · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
        simp only [List.cons.injEq, Symbol.terminal.injEq, and_true] at ha; subst ha
        simp [zmod2SymmVal]
      · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
        cases h0
      · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
        cases hBC
      · dsimp only [section4WitnessGrammar] at hr; rw [Finset.mem_singleton] at hr; subst hr
        cases hBC
    intro u v π
    induction π with
    | nil => rfl
    | cons p e ih =>
      rw [ArrowWalk.prodLabel_cons, ih, harc_lbl e, mul_one]
  have hW3_sub : witnessW3 zmod2SymmVal section4WitnessGrammar eV ⊆ {1} := by
    rintro x (⟨π, _, rfl⟩ | hx6)
    · rw [← prodLabel_mapWalkFromFin, hwalk_prod]
      exact Set.mem_singleton 1
    · rw [omega6, Set.mem_iUnion] at hx6; rcases hx6 with ⟨j, hj⟩
      rw [Set.mem_iUnion] at hj; rcases hj with ⟨_, _, ⟨π, hπ, rfl⟩, _, _, _⟩
      have hpos : 0 < @ArrowWalk.length (GraphVertex (Fin 1)) (DiagramArc section4WitnessGrammar)
          (eV.symm j) (eV.symm j)
            (@mapWalkFromFin (Fin 2 ⊕ Fin 2) section4WitnessGrammar 2 eV j j π) := by
        rw [@length_mapWalkFromFin (Fin 2 ⊕ Fin 2) section4WitnessGrammar 2 eV j j π]
        exact ArrowWalk.length_pos_of_mem_kleeneWalks hπ
      obtain ⟨hu, hv⟩ :=
        hwalk_nonnil (@mapWalkFromFin (Fin 2 ⊕ Fin 2) section4WitnessGrammar 2 eV j j π) hpos
      exact absurd (hu.symm.trans hv) (by decide)
  have hacc : algorithm44Accepts zmod2SymmVal section4WitnessGrammar eV :=
    (algorithm44Accepts_iff_witnessW3_subset_one zmod2SymmVal section4WitnessGrammar eV).mpr
      hW3_sub
  have hW3_eq : witnessW3 zmod2SymmVal section4WitnessGrammar eV = {1} := by
    refine Set.Subset.antisymm hW3_sub ?_; rintro x (rfl : x = 1)
    obtain ⟨w, hw⟩ := hred.1 section4WitnessGrammar.initial
    obtain ⟨π, _⟩ := derives_imp_exists_walk hcnf.isWeakCNF hw
    obtain ⟨q, hq_path⟩ := exists_isPath_of_walk π
    have hmem :
        ArrowWalk.prodLabel (groupDiagramLabel zmod2SymmVal section4WitnessGrammar) q ∈
          witnessW3 zmod2SymmVal section4WitnessGrammar eV :=
      Or.inl
        (omega3_subset_omega5 zmod2SymmVal section4WitnessGrammar eV ⟨q, hq_path, rfl⟩)
    exact (hW3_sub hmem) ▸ hmem
  exact ⟨section4WitnessGrammar, zmod2SymmVal, Sum.swap, 2, eV, hcnf, hred, Sum.swap_swap,
    hne_inv, hgen, hsymm, hacc, hW3_eq,
    witnessW3_eq_one_imp_witnessW2_eq_one zmod2SymmVal hcnf.isWeakCNF hred eV hW3_eq,
    algorithm44_sound_of_isCNF hcnf hred eV hacc⟩

end Papers.arxiv_2602_18305
