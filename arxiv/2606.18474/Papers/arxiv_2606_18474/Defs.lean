module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Ducourtial, "Tuples as sets",
   arXiv:2606.18474, https://arxiv.org/abs/2606.18474v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FinCases

/-!
# Tuples as Sets: Core Definitions and Foundational Lemmas

This module formalizes the iterated finite nonempty subset hierarchy $D_n$, the recursive
function classes $\mathcal{F}^{(k)}_n$, Kuratowski's ordered-pair encoding $f_K$, the
good-pair predicate, and the foundational lemmas of Sections 1 and 2 of Adrian Ducourtial,
*Tuples as sets* (`arXiv:2606.18474v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_18474.IteratedNonemptyFinset`: the hierarchy $D_0, D_1, D_2, \dots$, where
  $D_{n+1}$ is the type of finite nonempty subsets of $D_n$.
- `Papers.arxiv_2606_18474.mapLevel`, `Papers.arxiv_2606_18474.permLevel`: functorial action
  $\hat{\sigma}_n$ of maps and permutations on $D_n$.
- `Papers.arxiv_2606_18474.iota`: singleton embedding $\iota_n : D_0 \to D_n$.
- `Papers.arxiv_2606_18474.atom`: atom extraction map $\mathrm{atom}_n : D_n \to D_1$.
- `Papers.arxiv_2606_18474.fnClass`: the function class $\mathcal{F}^{(k)}_n$ of functions
  $D_0^k \to D_n$ generated from projections by nonempty finite set formation.
- `Papers.arxiv_2606_18474.kuratowskiFn`: Kuratowski's map
  $f_K(x_1, x_2) = \{\{x_1\}, \{x_1, x_2\}\} \in \mathcal{F}^{(2)}_2$ and its injectivity.
- `Papers.arxiv_2606_18474.IsGoodPair`: predicate stating $k \ge 1$, $n \ge 1$, and
  $\mathcal{F}^{(k)}_n$ contains an injective function.
- Foundational lemmas: `comp_proj_mem_fnClass`, `iota_injective`, `fnClass_perm_comm`,
  `atom_mem_fnClass_subset`, `atom_iota`.

## Source correspondence

- Example 1.1 (`ex`): `kuratowskiFn`, `kuratowskiFn_mem_fnClass`, `kuratowskiFn_injective`.
- Lemma 2.1 (`lem:var`): `comp_proj_mem_fnClass`.
- Definition 2.2: `iota`, `iota_mem_fnClass`.
- Lemma 2.3 (`lem:iota`): `iota_injective`.
- Definition 2.4: `mapLevel`, `permLevel`.
- Lemma 2.5 (`lem:permcomm`): `fnClass_perm_comm`.
- Definition 2.6: `atom`.
- Lemma 2.7 (`lem:atom`): `atom_mem_fnClass_subset`.
- Lemma 2.8 (`lem:atomiota`): `atom_iota`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_18474

universe u v w

/-- Type of finite nonempty subsets of $\alpha$, used as the step constructor of the hierarchy
$D_n$. -/
def NonemptyFinsetLevel (α : Type u) : Type u :=
  { s : Finset α // s.Nonempty }

/-- The iterated hierarchy of finite nonempty subsets $D_n$ over a base domain $D_0$:
$D_0$ is the base type and $D_{n+1}$ is the type of finite nonempty subsets of $D_n$. -/
abbrev IteratedNonemptyFinset (D₀ : Type u) : ℕ → Type u
  | 0 => D₀
  | n + 1 => NonemptyFinsetLevel (IteratedNonemptyFinset D₀ n)

section Hierarchy

variable {α : Type u} {D₀ : Type u} {n : ℕ}

/-- Construct an element of `NonemptyFinsetLevel α` from a finite nonempty subset of $\alpha$. -/
def mkLevel (s : Finset α) (hs : s.Nonempty) : NonemptyFinsetLevel α :=
  ⟨s, hs⟩

/-- Underlying finite subset of $\alpha$ for an element of `NonemptyFinsetLevel α`. -/
def unLevel (s : NonemptyFinsetLevel α) : Finset α :=
  s.1

/-- Every element of `NonemptyFinsetLevel α` is nonempty as a finite subset of $\alpha$. -/
lemma unLevel_nonempty (s : NonemptyFinsetLevel α) : (unLevel s).Nonempty :=
  s.2

@[simp, grind =]
lemma unLevel_mkLevel (s : Finset α) (hs : s.Nonempty) :
    unLevel (mkLevel s hs) = s :=
  rfl

@[simp, grind =]
lemma mkLevel_unLevel (s : NonemptyFinsetLevel α) :
    mkLevel (unLevel s) (unLevel_nonempty s) = s :=
  Subtype.ext rfl

/-- Two elements constructed via `mkLevel` are equal if and only if their underlying finite
subsets are equal. -/
lemma mkLevel_inj {s t : Finset α} {hs : s.Nonempty} {ht : t.Nonempty} :
    mkLevel s hs = mkLevel t ht ↔ s = t :=
  Subtype.ext_iff

/-- Extensionality for elements of `NonemptyFinsetLevel α` (and hence $D_{n+1}$). -/
@[ext]
lemma levelExt {s t : NonemptyFinsetLevel α}
    (h : ∀ x, x ∈ unLevel s ↔ x ∈ unLevel t) : s = t :=
  Subtype.ext (Finset.ext h)

/-- Canonical equivalence between `NonemptyFinsetLevel α` and `{ s : Finset α // s.Nonempty }`. -/
def levelEquiv (α : Type u) :
    NonemptyFinsetLevel α ≃ { s : Finset α // s.Nonempty } where
  toFun s := ⟨unLevel s, unLevel_nonempty s⟩
  invFun s := mkLevel s.1 s.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
lemma levelEquiv_apply (s : NonemptyFinsetLevel α) :
    levelEquiv α s = ⟨unLevel s, unLevel_nonempty s⟩ :=
  rfl

@[simp]
lemma levelEquiv_symm_apply (s : { s : Finset α // s.Nonempty }) :
    (levelEquiv α).symm s = mkLevel s.1 s.2 :=
  rfl

/-- Finiteness of `NonemptyFinsetLevel α` inherited from finiteness of $\alpha$. -/
noncomputable instance instFintypeNonemptyFinsetLevel [Fintype α] :
    Fintype (NonemptyFinsetLevel α) :=
  Fintype.ofEquiv { s : Finset α // s.Nonempty } (levelEquiv α).symm

end Hierarchy

section MapLevel

/-- Functorial action $\hat{\sigma}_n : D_n \to D'_n$ induced by a map $\sigma : D_0 \to D'_0$. -/
noncomputable def mapLevel {α : Type u} {β : Type v} (σ : α → β) :
    ∀ n : ℕ, IteratedNonemptyFinset α n → IteratedNonemptyFinset β n
  | 0, x => σ x
  | n + 1, s =>
    let _ := Classical.decEq (IteratedNonemptyFinset β n)
    mkLevel ((unLevel s).image (mapLevel σ n)) ((unLevel_nonempty s).image _)

@[simp, grind =]
lemma mapLevel_zero {α : Type u} {β : Type v} (σ : α → β) (x : α) :
    mapLevel σ 0 x = σ x :=
  rfl

@[simp, grind =]
lemma mem_unLevel_mapLevel_succ {α : Type u} {β : Type v} (σ : α → β) (n : ℕ)
    (s : IteratedNonemptyFinset α (n + 1)) (y : IteratedNonemptyFinset β n) :
    y ∈ unLevel (mapLevel σ (n + 1) s) ↔ ∃ x ∈ unLevel s, mapLevel σ n x = y := by
  change y ∈ @Finset.image _ _ (Classical.decEq _) (mapLevel σ n) (unLevel s) ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- Underlying finite set of $\hat{\sigma}_{n+1}(s)$ as the image of $s$ under $\hat{\sigma}_n$. -/
lemma unLevel_mapLevel_succ {α : Type u} {β : Type v} (σ : α → β) (n : ℕ)
    [DecidableEq (IteratedNonemptyFinset β n)]
    (s : IteratedNonemptyFinset α (n + 1)) :
    unLevel (mapLevel σ (n + 1) s) = (unLevel s).image (mapLevel σ n) := by
  ext y
  simp [mem_unLevel_mapLevel_succ]

@[simp]
lemma mapLevel_id {α : Type u} :
    ∀ (n : ℕ) (s : IteratedNonemptyFinset α n), mapLevel id n s = s
  | 0, _ => rfl
  | n + 1, s => by
    ext x
    simp only [mem_unLevel_mapLevel_succ]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [mapLevel_id n y]
    · intro hx
      exact ⟨x, hx, mapLevel_id n x⟩

/-- Functoriality of `mapLevel` under composition of base maps. -/
lemma mapLevel_comp {α : Type u} {β : Type v} {γ : Type w}
    (τ : β → γ) (σ : α → β) :
    ∀ (n : ℕ) (s : IteratedNonemptyFinset α n),
      mapLevel (τ ∘ σ) n s = mapLevel τ n (mapLevel σ n s)
  | 0, _ => rfl
  | n + 1, s => by
    ext z
    simp only [mem_unLevel_mapLevel_succ]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨mapLevel σ n x, ⟨x, hx, rfl⟩, (mapLevel_comp τ σ n x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, mapLevel_comp τ σ n x⟩

/-- Injectivity of `mapLevel` inherited from injectivity of the base map. -/
lemma mapLevel_injective {α : Type u} {β : Type v} {σ : α → β}
    (hσ : Function.Injective σ) :
    ∀ n : ℕ, Function.Injective (mapLevel σ n)
  | 0 => hσ
  | n + 1 => by
    intro s t hst
    classical
    have hun : (unLevel s).image (mapLevel σ n) = (unLevel t).image (mapLevel σ n) := by
      rw [← unLevel_mapLevel_succ, hst, unLevel_mapLevel_succ]
    ext x
    rw [← (mapLevel_injective hσ n).mem_finset_image, hun,
      (mapLevel_injective hσ n).mem_finset_image]

/-- Permutation $\hat{\sigma}_n$ on $D_n$ induced by a permutation $\sigma$ of $D_0$. -/
noncomputable def permLevel {D₀ : Type u} (σ : Equiv.Perm D₀) (n : ℕ) :
    Equiv.Perm (IteratedNonemptyFinset D₀ n) where
  toFun := mapLevel σ n
  invFun := mapLevel σ.symm n
  left_inv s := by
    rw [← mapLevel_comp, Equiv.symm_comp_self, mapLevel_id]
  right_inv s := by
    rw [← mapLevel_comp, Equiv.self_comp_symm, mapLevel_id]

@[simp, grind =]
lemma permLevel_apply {D₀ : Type u} (σ : Equiv.Perm D₀) (n : ℕ)
    (s : IteratedNonemptyFinset D₀ n) :
    permLevel σ n s = mapLevel σ n s :=
  rfl

@[simp, grind =]
lemma permLevel_symm_apply {D₀ : Type u} (σ : Equiv.Perm D₀) (n : ℕ)
    (s : IteratedNonemptyFinset D₀ n) :
    (permLevel σ n).symm s = mapLevel σ.symm n s :=
  rfl

end MapLevel

section IotaAndAtom

variable {D₀ : Type u}

/-- Singleton embedding $\iota_n : D_0 \to D_n$ defined by $\iota_0(x) = x$ and
$\iota_{n+1}(x) = \{\iota_n(x)\}$. -/
def iota (D₀ : Type u) : ∀ n : ℕ, D₀ → IteratedNonemptyFinset D₀ n
  | 0, x => x
  | n + 1, x => mkLevel {iota D₀ n x} (Finset.singleton_nonempty _)

@[simp, grind =]
lemma iota_zero (x : D₀) : iota D₀ 0 x = x :=
  rfl

@[simp, grind =]
lemma iota_succ (n : ℕ) (x : D₀) :
    iota D₀ (n + 1) x = mkLevel {iota D₀ n x} (Finset.singleton_nonempty _) :=
  rfl

/-- For every $n \ge 0$, the singleton embedding $\iota_n$ is injective. -/
theorem iota_injective (n : ℕ) : Function.Injective (iota D₀ n) := by
  induction n with
  | zero => intro x y h; exact h
  | succ n ih =>
    intro x y h
    have h1 : ({iota D₀ n x} : Finset _) = {iota D₀ n y} := congrArg unLevel h
    exact ih (Finset.singleton_injective h1)

/-- Naturality of the singleton embedding $\iota_n$ with respect to `mapLevel`. -/
lemma mapLevel_iota {α : Type u} {β : Type v} (σ : α → β) :
    ∀ (n : ℕ) (x : α), mapLevel σ n (iota α n x) = iota β n (σ x)
  | 0, _ => rfl
  | n + 1, x => by
    ext y
    simp [iota_succ, mapLevel_iota σ n x, eq_comm]

/-- Atom extraction map $\mathrm{atom}_n : D_n \to D_1$ collecting all base elements
appearing in an element of $D_n$. -/
noncomputable def atom (D₀ : Type u) :
    ∀ n : ℕ, IteratedNonemptyFinset D₀ n → IteratedNonemptyFinset D₀ 1
  | 0, x => mkLevel ({x} : Finset D₀) (Finset.singleton_nonempty x)
  | n + 1, s =>
    let _ := Classical.decEq D₀
    mkLevel ((unLevel s).biUnion fun t ↦ unLevel (atom D₀ n t))
      (by
        obtain ⟨t, ht⟩ := unLevel_nonempty s
        obtain ⟨a, ha⟩ := unLevel_nonempty (atom D₀ n t)
        exact ⟨a, Finset.mem_biUnion.mpr ⟨t, ht, ha⟩⟩)

@[simp, grind =]
lemma atom_zero (x : D₀) :
    atom D₀ 0 x = mkLevel ({x} : Finset D₀) (Finset.singleton_nonempty x) :=
  rfl

@[simp, grind =]
lemma mem_unLevel_atom_succ (n : ℕ) (s : IteratedNonemptyFinset D₀ (n + 1))
    (a : IteratedNonemptyFinset D₀ 0) :
    a ∈ unLevel (atom D₀ (n + 1) s) ↔ ∃ t ∈ unLevel s, a ∈ unLevel (atom D₀ n t) := by
  change a ∈ @Finset.biUnion _ _ (Classical.decEq D₀) (unLevel s)
    (fun t ↦ unLevel (atom D₀ n t)) ↔ _
  exact @Finset.mem_biUnion _ _ (unLevel s) (fun t ↦ unLevel (atom D₀ n t))
    (Classical.decEq D₀) a

/-- Underlying finite set of $\mathrm{atom}_{n+1}(s)$ as a biUnion over $t \in s$. -/
lemma unLevel_atom_succ [DecidableEq D₀] (n : ℕ) (s : IteratedNonemptyFinset D₀ (n + 1)) :
    unLevel (atom D₀ (n + 1) s) = (unLevel s).biUnion fun t ↦ unLevel (atom D₀ n t) := by
  ext a
  exact (mem_unLevel_atom_succ n s a).trans Finset.mem_biUnion.symm

/-- For every $n \ge 0$ and $x \in D_0$, $\mathrm{atom}_n(\iota_n(x)) = \{x\}$. -/
theorem atom_iota (n : ℕ) (x : D₀) :
    atom D₀ n (iota D₀ n x) =
      mkLevel ({x} : Finset D₀) (Finset.singleton_nonempty x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply levelExt
    intro y
    rw [iota_succ, mem_unLevel_atom_succ]
    simp [ih]

end IotaAndAtom

section FunctionClasses

variable {D₀ : Type u}

/-- The $i$-th $k$-ary projection $(x_1, \dots, x_k) \mapsto x_i$ in $\mathcal{F}^{(k)}_0$. -/
def projFn (D₀ : Type u) (k : ℕ) (i : Fin k) :
    (Fin k → D₀) → IteratedNonemptyFinset D₀ 0 :=
  fun x ↦ x i

@[simp, grind =]
lemma projFn_apply (k : ℕ) (i : Fin k) (x : Fin k → D₀) :
    projFn D₀ k i x = x i :=
  rfl

/-- Form a function $D_0^k \to D_{n+1}$ from a nonempty finite family $\mathcal{G}$ of
functions $D_0^k \to D_n$ via $\mathbf{x} \mapsto \{g(\mathbf{x}) : g \in \mathcal{G}\}$. -/
noncomputable def collectFn {k n : ℕ}
    (G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ n))
    (hG : G.Nonempty) :
    (Fin k → D₀) → IteratedNonemptyFinset D₀ (n + 1) :=
  let _ := Classical.decEq (IteratedNonemptyFinset D₀ n)
  fun x ↦ mkLevel (G.image fun g ↦ g x) (hG.image _)

@[simp, grind =]
lemma mem_unLevel_collectFn {k n : ℕ}
    (G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ n))
    (hG : G.Nonempty) (x : Fin k → D₀) (y : IteratedNonemptyFinset D₀ n) :
    y ∈ unLevel (collectFn G hG x) ↔ ∃ g ∈ G, g x = y := by
  change y ∈ @Finset.image _ _ (Classical.decEq _) (fun g ↦ g x) G ↔ _
  exact @Finset.mem_image _ _ (Classical.decEq _) _ _ _

/-- Underlying finite set of `collectFn G hG x` as the image of `G` under evaluation at `x`. -/
lemma unLevel_collectFn {k n : ℕ} [DecidableEq (IteratedNonemptyFinset D₀ n)]
    (G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ n))
    (hG : G.Nonempty) (x : Fin k → D₀) :
    unLevel (collectFn G hG x) = G.image fun g ↦ g x := by
  ext y
  simp [mem_unLevel_collectFn]

/-- The function class $\mathcal{F}^{(k)}_n \subseteq (D_0^k \to D_n)$ defined recursively on $n$:
- $\mathcal{F}^{(k)}_0$ is the set of $k$-ary projections on $D_0$;
- $\mathcal{F}^{(k)}_{n+1}$ is the set of maps
  $\mathbf{x} \mapsto \{g(\mathbf{x}) : g \in \mathcal{G}\}$ for nonempty finite
  $\mathcal{G} \subseteq \mathcal{F}^{(k)}_n$. -/
def fnClass (D₀ : Type u) (k : ℕ) :
    ∀ n : ℕ, Set ((Fin k → D₀) → IteratedNonemptyFinset D₀ n)
  | 0 => { f | ∃ i : Fin k, f = projFn D₀ k i }
  | n + 1 =>
    { f | ∃ (G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ n))
        (hG : G.Nonempty), (∀ g ∈ G, g ∈ fnClass D₀ k n) ∧ f = collectFn G hG }

@[simp, grind =]
lemma mem_fnClass_zero_iff {k : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ 0} :
    f ∈ fnClass D₀ k 0 ↔ ∃ i : Fin k, f = projFn D₀ k i :=
  Iff.rfl

/-- Every coordinate projection belongs to $\mathcal{F}^{(k)}_0$. -/
lemma projFn_mem_fnClass (k : ℕ) (i : Fin k) :
    projFn D₀ k i ∈ fnClass D₀ k 0 :=
  ⟨i, rfl⟩

@[simp, grind =]
lemma mem_fnClass_succ_iff {k n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ (n + 1)} :
    f ∈ fnClass D₀ k (n + 1) ↔
      ∃ (G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ n))
        (hG : G.Nonempty), (∀ g ∈ G, g ∈ fnClass D₀ k n) ∧ f = collectFn G hG :=
  Iff.rfl

/-- Applying `collectFn` to a nonempty finite subset of $\mathcal{F}^{(k)}_n$ yields an element
of $\mathcal{F}^{(k)}_{n+1}$. -/
lemma collectFn_mem_fnClass {k n : ℕ}
    {G : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ n)}
    (hG : G.Nonempty) (hG_sub : ∀ g ∈ G, g ∈ fnClass D₀ k n) :
    collectFn G hG ∈ fnClass D₀ k (n + 1) :=
  ⟨G, hG, hG_sub, rfl⟩

/-- Every function class $\mathcal{F}^{(k)}_n$ is finite. -/
theorem fnClass_finite (D₀ : Type u) (k : ℕ) :
    ∀ n : ℕ, (fnClass D₀ k n).Finite
  | 0 => by
    classical
    refine (Finset.univ.image (projFn D₀ k)).finite_toSet.subset ?_
    rintro _ ⟨i, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  | n + 1 => by
    classical
    obtain ⟨F, hF⟩ := (fnClass_finite D₀ k n).exists_finset_coe
    let S : Finset ((Fin k → D₀) → IteratedNonemptyFinset D₀ (n + 1)) :=
      (F.powerset.filter Finset.Nonempty).attach.image fun G ↦
        collectFn G.1 (Finset.mem_filter.mp G.2).2
    refine S.finite_toSet.subset fun f hf ↦ ?_
    rcases hf with ⟨G, hG, hG_sub, rfl⟩
    have hGF : G ∈ F.powerset.filter Finset.Nonempty := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨fun g hg ↦ ?_, hG⟩
      have : g ∈ (F : Set _) := hF.symm ▸ hG_sub g hg
      exact Finset.mem_coe.mp this
    rw [Finset.mem_coe, Finset.mem_image]
    exact ⟨⟨G, hGF⟩, Finset.mem_attach _ _, rfl⟩

/-- Equivalence with the set-based formulation: $f \in \mathcal{F}^{(k)}_{n+1}$ iff there is a
nonempty set $\mathcal{G} \subseteq \mathcal{F}^{(k)}_n$ realizing $f(\mathbf{x})$. -/
lemma mem_fnClass_succ_set_iff {k n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ (n + 1)} :
    f ∈ fnClass D₀ k (n + 1) ↔
      ∃ (G : Set ((Fin k → D₀) → IteratedNonemptyFinset D₀ n)),
        G.Nonempty ∧ G ⊆ fnClass D₀ k n ∧
          ∀ x, (unLevel (f x) : Set (IteratedNonemptyFinset D₀ n)) = (fun g ↦ g x) '' G := by
  classical
  constructor
  · rintro ⟨G, hG, hG_sub, rfl⟩
    refine ⟨(G : Set _), Finset.coe_nonempty.mpr hG,
      fun g hg ↦ hG_sub g (Finset.mem_coe.mp hg), fun x ↦ ?_⟩
    simp [unLevel_collectFn]
  · rintro ⟨G, hG_ne, hG_sub, hf⟩
    have hG_fin : G.Finite := (fnClass_finite D₀ k n).subset hG_sub
    refine ⟨hG_fin.toFinset, hG_fin.toFinset_nonempty.mpr hG_ne, ?_, ?_⟩
    · intro g hg
      exact hG_sub (hG_fin.mem_toFinset.mp hg)
    · ext x y
      have hxy : y ∈ (unLevel (f x) : Set _) ↔ y ∈ (fun g ↦ g x) '' G := by
        rw [hf x]
      simpa [Finset.mem_coe, hG_fin.mem_toFinset] using hxy

end FunctionClasses

section ExampleAndFoundations

variable {D₀ : Type u}

/-- Kuratowski's ordered-pair function $f_K : D_0^2 \to D_2$ sending $(x_1, x_2)$ to
$\{\{x_1\}, \{x_1, x_2\}\}$. -/
noncomputable def kuratowskiFn (D₀ : Type u) (x : Fin 2 → D₀) :
    IteratedNonemptyFinset D₀ 2 :=
  let _ := Classical.decEq D₀
  let _ := Classical.decEq (IteratedNonemptyFinset D₀ 1)
  mkLevel
    {mkLevel {x 0} (Finset.singleton_nonempty _),
      mkLevel {x 0, x 1} (Finset.insert_nonempty _ _)}
    (Finset.insert_nonempty _ _)

@[simp, grind =]
lemma mem_unLevel_kuratowskiFn (x : Fin 2 → D₀) (s : IteratedNonemptyFinset D₀ 1) :
    s ∈ unLevel (kuratowskiFn D₀ x) ↔
      (∀ z, z ∈ unLevel s ↔ z = x 0) ∨ (∀ z, z ∈ unLevel s ↔ z = x 0 ∨ z = x 1) := by
  have h_ext : ∀ a b : IteratedNonemptyFinset D₀ 1,
      a = b ↔ ∀ z, z ∈ unLevel a ↔ z ∈ unLevel b :=
    fun a b ↦ ⟨fun h z ↦ by rw [h], fun h ↦ levelExt h⟩
  change s ∈ (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq _))
    (mkLevel {x 0} (Finset.singleton_nonempty _))
    {mkLevel
      (@Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq D₀)) (x 0) {x 1})
      (@Finset.insert_nonempty _ (Classical.decEq D₀) _ _)}) ↔ _
  rw [@Finset.mem_insert _ (Classical.decEq _), Finset.mem_singleton, h_ext, h_ext]
  simp only [unLevel_mkLevel, @Finset.mem_insert _ (Classical.decEq D₀), Finset.mem_singleton]

/-- Characterization of membership in $f_K(\mathbf{x})$ in terms of `mkLevel` when $D_0$ has
decidable equality. -/
lemma mem_unLevel_kuratowskiFn_iff_mkLevel [DecidableEq D₀] (x : Fin 2 → D₀)
    (s : IteratedNonemptyFinset D₀ 1) :
    s ∈ unLevel (kuratowskiFn D₀ x) ↔
      s = mkLevel {x 0} (Finset.singleton_nonempty _) ∨
        s = mkLevel {x 0, x 1} (Finset.insert_nonempty _ _) := by
  rw [mem_unLevel_kuratowskiFn]
  constructor
  · rintro (h | h)
    · exact Or.inl (levelExt fun z ↦ by simp [h z])
    · exact Or.inr (levelExt fun z ↦ by simp [h z])
  · rintro (rfl | rfl)
    · exact Or.inl fun z ↦ by simp
    · exact Or.inr fun z ↦ by simp

/-- Kuratowski's ordered-pair function $f_K$ belongs to $\mathcal{F}^{(2)}_2$. -/
theorem kuratowskiFn_mem_fnClass (D₀ : Type u) :
    kuratowskiFn D₀ ∈ fnClass D₀ 2 2 := by
  classical
  let g₁ : (Fin 2 → D₀) → IteratedNonemptyFinset D₀ 1 :=
    collectFn {projFn D₀ 2 0} (Finset.singleton_nonempty _)
  let g₂ : (Fin 2 → D₀) → IteratedNonemptyFinset D₀ 1 :=
    collectFn {projFn D₀ 2 0, projFn D₀ 2 1} (Finset.insert_nonempty _ _)
  have hg₁ : g₁ ∈ fnClass D₀ 2 1 := by
    refine collectFn_mem_fnClass _ fun g hg ↦ ?_
    rw [Finset.mem_singleton] at hg
    exact hg ▸ projFn_mem_fnClass 2 0
  have hg₂ : g₂ ∈ fnClass D₀ 2 1 := by
    refine collectFn_mem_fnClass _ fun g hg ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact projFn_mem_fnClass 2 0
    · exact projFn_mem_fnClass 2 1
  refine ⟨{g₁, g₂}, Finset.insert_nonempty _ _, ?_, ?_⟩
  · intro g hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · exact hg₁
    · exact hg₂
  · funext x
    apply levelExt
    intro s
    rw [mem_unLevel_kuratowskiFn_iff_mkLevel, mem_unLevel_collectFn]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · refine ⟨g₁, Or.inl rfl, levelExt fun z ↦ ?_⟩
        simp only [g₁]
        rw [mem_unLevel_collectFn]
        simp [eq_comm]
      · refine ⟨g₂, Or.inr rfl, levelExt fun z ↦ ?_⟩
        simp only [g₂]
        rw [mem_unLevel_collectFn]
        simp [eq_comm]
    · rintro ⟨g, rfl | rfl, rfl⟩
      · refine Or.inl (levelExt fun z ↦ ?_)
        simp only [g₁]
        rw [mem_unLevel_collectFn]
        simp [eq_comm]
      · refine Or.inr (levelExt fun z ↦ ?_)
        simp only [g₂]
        rw [mem_unLevel_collectFn]
        simp [eq_comm]

/-- Kuratowski's ordered-pair function $f_K : D_0^2 \to D_2$ is injective over any domain $D_0$. -/
theorem kuratowskiFn_injective (D₀ : Type u) :
    Function.Injective (kuratowskiFn D₀) := by
  classical
  intro x y hxy
  have hmem_iff : ∀ s, s ∈ unLevel (kuratowskiFn D₀ x) ↔ s ∈ unLevel (kuratowskiFn D₀ y) :=
    fun s ↦ by rw [hxy]
  have hx₀ : x 0 = y 0 := by
    have hmem := (hmem_iff (mkLevel {x 0} (Finset.singleton_nonempty _))).mp
      ((mem_unLevel_kuratowskiFn_iff_mkLevel x _).mpr (Or.inl rfl))
    rw [mem_unLevel_kuratowskiFn_iff_mkLevel] at hmem
    rcases hmem with h1 | h2
    · exact Finset.singleton_injective (mkLevel_inj.mp h1)
    · have h2' : ({x 0} : Finset D₀) = {y 0, y 1} := mkLevel_inj.mp h2
      have hy0 : y 0 ∈ ({y 0, y 1} : Finset D₀) := by simp
      rw [← h2', Finset.mem_singleton] at hy0
      exact hy0.symm
  have hx₁ : x 1 = y 1 := by
    by_cases h01 : x 0 = x 1
    · have hmem := (hmem_iff (mkLevel {y 0, y 1} (Finset.insert_nonempty _ _))).mpr
        ((mem_unLevel_kuratowskiFn_iff_mkLevel y _).mpr (Or.inr rfl))
      rw [mem_unLevel_kuratowskiFn_iff_mkLevel] at hmem
      rcases hmem with h1 | h2
      · have h1' : ({y 0, y 1} : Finset D₀) = {x 0} := mkLevel_inj.mp h1
        have hy1 : y 1 ∈ ({y 0, y 1} : Finset D₀) := by simp
        rw [h1', Finset.mem_singleton] at hy1
        exact h01.symm.trans hy1.symm
      · have h2' : ({y 0, y 1} : Finset D₀) = {x 0, x 1} := mkLevel_inj.mp h2
        have hy1 : y 1 ∈ ({y 0, y 1} : Finset D₀) := by simp
        rw [h2', Finset.mem_insert, Finset.mem_singleton] at hy1
        rcases hy1 with h | h
        · exact h01.symm.trans h.symm
        · exact h.symm
    · have hmem := (hmem_iff (mkLevel {x 0, x 1} (Finset.insert_nonempty _ _))).mp
        ((mem_unLevel_kuratowskiFn_iff_mkLevel x _).mpr (Or.inr rfl))
      rw [mem_unLevel_kuratowskiFn_iff_mkLevel] at hmem
      rcases hmem with h1 | h2
      · have h1' : ({x 0, x 1} : Finset D₀) = {y 0} := mkLevel_inj.mp h1
        have hx1 : x 1 ∈ ({x 0, x 1} : Finset D₀) := by simp
        rw [h1', Finset.mem_singleton] at hx1
        exact absurd (hx₀.trans hx1.symm) h01
      · have h2' : ({x 0, x 1} : Finset D₀) = {y 0, y 1} := mkLevel_inj.mp h2
        have hx1 : x 1 ∈ ({x 0, x 1} : Finset D₀) := by simp
        rw [h2', Finset.mem_insert, Finset.mem_singleton] at hx1
        rcases hx1 with h | h
        · exact absurd (hx₀.trans h.symm) h01
        · exact h
  ext i
  fin_cases i
  · exact hx₀
  · exact hx₁

/-- A pair $(k, n)$ of positive integers ($k \ge 1$, $n \ge 1$) is *good* over $D_0$ if
$\mathcal{F}^{(k)}_n$ contains an injective function. -/
def IsGoodPair (D₀ : Type u) (k n : ℕ) : Prop :=
  1 ≤ k ∧ 1 ≤ n ∧ ∃ f ∈ fnClass D₀ k n, Function.Injective f

@[simp, grind =]
lemma isGoodPair_iff {k n : ℕ} :
    IsGoodPair D₀ k n ↔ 1 ≤ k ∧ 1 ≤ n ∧ ∃ f ∈ fnClass D₀ k n, Function.Injective f :=
  Iff.rfl

/-- Substituting $k$ coordinate projections $\pi_{(1)}, \dots, \pi_{(k)} \in
\mathcal{F}^{(\ell)}_0$ into $f \in \mathcal{F}^{(k)}_n$ yields a function in
$\mathcal{F}^{(\ell)}_n$. -/
theorem comp_proj_mem_fnClass {k l n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ n}
    (hf : f ∈ fnClass D₀ k n)
    {π : Fin k → (Fin l → D₀) → D₀}
    (hπ : ∀ i : Fin k, π i ∈ fnClass D₀ l 0) :
    (fun x : Fin l → D₀ ↦ f (fun i ↦ π i x)) ∈ fnClass D₀ l n := by
  induction n with
  | zero =>
    rcases hf with ⟨i, rfl⟩
    exact hπ i
  | succ n ih =>
    classical
    rcases hf with ⟨G, hG, hG_sub, rfl⟩
    let G' : Finset ((Fin l → D₀) → IteratedNonemptyFinset D₀ n) :=
      G.image fun g x ↦ g (fun i ↦ π i x)
    refine ⟨G', hG.image _, ?_, ?_⟩
    · intro g' hg'
      rcases Finset.mem_image.mp hg' with ⟨g, hg, rfl⟩
      exact ih (hG_sub g hg)
    · ext x s
      simp [G']

/-- Reindexing coordinates of $f \in \mathcal{F}^{(k)}_n$ along any map
$\sigma : \mathrm{Fin}\ k \to \mathrm{Fin}\ \ell$ stays in $\mathcal{F}^{(\ell)}_n$. -/
lemma comp_reindex_mem_fnClass {k l n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ n}
    (hf : f ∈ fnClass D₀ k n) (σ : Fin k → Fin l) :
    (fun x : Fin l → D₀ ↦ f (x ∘ σ)) ∈ fnClass D₀ l n :=
  comp_proj_mem_fnClass hf (π := fun i ↦ projFn D₀ l (σ i)) fun i ↦ projFn_mem_fnClass l (σ i)

/-- The singleton embedding $\iota_n$ belongs to $\mathcal{F}^{(1)}_n$ for all $n \ge 0$. -/
theorem iota_mem_fnClass (D₀ : Type u) (n : ℕ) :
    (fun x : Fin 1 → D₀ ↦ iota D₀ n (x 0)) ∈ fnClass D₀ 1 n := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    refine ⟨{fun x : Fin 1 → D₀ ↦ iota D₀ n (x 0)}, Finset.singleton_nonempty _, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_singleton.mp hg]
      exact ih
    · ext x s
      simp [iota_succ, eq_comm]

/-- Naturality of functions $f \in \mathcal{F}^{(k)}_n$ under arbitrary maps
$\sigma : D_0 \to D_0$: $f(\sigma \circ \mathbf{x}) = \hat{\sigma}_n(f(\mathbf{x}))$. -/
lemma fnClass_mapLevel_comm {k n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ n}
    (hf : f ∈ fnClass D₀ k n) (σ : D₀ → D₀) (x : Fin k → D₀) :
    f (σ ∘ x) = mapLevel σ n (f x) := by
  induction n with
  | zero =>
    rcases hf with ⟨i, rfl⟩
    rfl
  | succ n ih =>
    rcases hf with ⟨G, hG, hG_sub, rfl⟩
    ext s
    simp only [mem_unLevel_collectFn, mem_unLevel_mapLevel_succ]
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨g x, ⟨g, hg, rfl⟩, (ih (hG_sub g hg)).symm⟩
    · rintro ⟨_, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨g, hg, ih (hG_sub g hg)⟩

/-- For every $f \in \mathcal{F}^{(k)}_n$ and permutation $\sigma$ of $D_0$,
$f(\sigma \circ \mathbf{x}) = \hat{\sigma}_n(f(\mathbf{x}))$. -/
theorem fnClass_perm_comm {k n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ n}
    (hf : f ∈ fnClass D₀ k n) (σ : Equiv.Perm D₀) (x : Fin k → D₀) :
    f (σ ∘ x) = permLevel σ n (f x) :=
  fnClass_mapLevel_comm hf σ x

/-- For every $f \in \mathcal{F}^{(k)}_n$ and $\mathbf{x} \in D_0^k$, every atom in
$\mathrm{atom}_n(f(\mathbf{x}))$ is a coordinate of $\mathbf{x}$. -/
theorem atom_mem_fnClass_subset {k n : ℕ}
    {f : (Fin k → D₀) → IteratedNonemptyFinset D₀ n}
    (hf : f ∈ fnClass D₀ k n) (x : Fin k → D₀) :
    ∀ a ∈ unLevel (atom D₀ n (f x)), ∃ i : Fin k, x i = a := by
  induction n with
  | zero =>
    rcases hf with ⟨i, rfl⟩
    intro a ha
    rw [atom_zero, projFn_apply, unLevel_mkLevel, Finset.mem_singleton] at ha
    exact ⟨i, ha.symm⟩
  | succ n ih =>
    rcases hf with ⟨G, hG, hG_sub, rfl⟩
    intro a ha
    rw [mem_unLevel_atom_succ] at ha
    rcases ha with ⟨t, ht, ha_t⟩
    rcases (mem_unLevel_collectFn G hG x t).mp ht with ⟨g, hg, rfl⟩
    exact ih (hG_sub g hg) a ha_t

end ExampleAndFoundations

end Papers.arxiv_2606_18474
