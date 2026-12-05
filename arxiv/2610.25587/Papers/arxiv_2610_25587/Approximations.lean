module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Miller, "Two Generalizations of the G_0
   Dichotomy", arXiv:2610.25587, https://arxiv.org/abs/2610.25587. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.Descriptive.QuasiBorel
public import Papers.arxiv_2610_25587.UniformAnalytic
public import Papers.arxiv_2610_25587.UniformSeparation
public import TauCeti.SetTheory.Descriptive.GSGraph

import TauCeti.Topology.Instances.CantorSpace

/-!
# Approximations, $\sigma$-Configurations, Terminality, and Fusion Limits

This module formalizes the approximation and $\sigma$-configuration machinery from Section 3
(*The uniform $\mathbb{G}_0$ dichotomy*) of B. Miller, *"Two Generalizations of the
$\mathbb{G}_0$ Dichotomy"* (`arXiv:2610.25587`):

1. **Approximations and one-step extensions (`Approximation`, `IsOneStepExtension`)**:
   finite approximations $a = (n^a, \phi^a, (\psi_k^a)_{k < n^a})$ mapping binary words of length
   $n^a$ (respectively $n^a - (k + 1)$) to natural-number words of length $n^a$, countability of
   the type of all approximations (`Countable Approximation`), the unique length-`0` approximation
   `baseApprox`, and the prefix-extension relation `IsOneStepExtension`.
2. **$\sigma$-Configurations, compatibility, and terminality (`SigmaConfig`, `IsTerminalAt`,
   `IsTerminalOn`, `terminalSet`, `localTerminalSet`)**:
   configurations $\gamma$ at $\sigma \in \mathbb{N} \to K$ sending canonical $\mathbb{G}_0$-edges
   $(s_k \frown \mathrm{false} \frown v, s_k \frown \mathrm{true} \frown v)$ to $\psi$-edges,
   compatibility with sets and approximations, $Z$-terminality at $\sigma$ and on $U$, and the
   terminal sets $A(a, Z)$ (`terminalSet`) and $A_s(a, Z)$ (`localTerminalSet`).
3. **Section independence of terminal sets (`terminalSet_section_independent`)**:
   if $a$ is $Z$-terminal at $\sigma$, then the vertical section $A(a, Z)_\sigma$ is
   $G_\sigma$-independent, and if $a$ is $Z$-terminal on $U$, then $A(a, Z) \cap (U \times X)$
   is $G$-section-independent (`isSectionIndependent_terminalSet_of_isTerminalOn`,
   `isSectionIndependent_localTerminalSet_of_isTerminalOn`).
4. **Uniformly analytic sections (`terminalSet_hasUniformlyAnalyticSections`,
   `localTerminalSet_hasUniformlyAnalyticSections`)**:
   when $K$ is discrete, $X$ is Hausdorff, $C, D$ are closed, $\phi, \psi$ are continuous with
   $\phi$ parameter-preserving, and $B \subseteq (\mathbb{N} \to K) \times X$ is quasi-Borel,
   both $A(a, B)$ and $A_s(a, B)$ have uniformly analytic sections.
5. **Fusion limit construction (`exists_continuous_hom_gZero_of_fusionChain`)**:
   from a chain of one-step extensions $(a_n)_{n \in \mathbb{N}}$, nested cylinders
   $(s_n)_{n \in \mathbb{N}}$, $\sigma_n \in \mathcal{N}_{s_n}$, and compatible
   $\sigma_n$-configurations $\gamma_n$, extraction of $\sigma = \bigcup_n s_n$ and a continuous
   digraph homomorphism $\pi : (\mathbb{N} \to \mathrm{Bool}) \to X$ from $\mathbb{G}_0$ to
   $G_\sigma$.

## Main declarations

- `Papers.arxiv_2610_25587.Approximation`, `Papers.arxiv_2610_25587.Approximation.ext_of_eq`,
  `Papers.arxiv_2610_25587.baseApprox`,
  `Papers.arxiv_2610_25587.eq_baseApprox_of_n_eq_zero`,
  `Papers.arxiv_2610_25587.IsOneStepExtension`,
  `Papers.arxiv_2610_25587.isOneStepExtension_def`,
  `Papers.arxiv_2610_25587.isOneStepExtension_iff`.
- `Papers.arxiv_2610_25587.SigmaConfig`,
  `Papers.arxiv_2610_25587.SigmaConfig.CompatibleWithSet`,
  `Papers.arxiv_2610_25587.SigmaConfig.compatibleWithSet_def`,
  `Papers.arxiv_2610_25587.SigmaConfig.compatibleWithSet_iff`,
  `Papers.arxiv_2610_25587.SigmaConfig.CompatibleWithApprox`,
  `Papers.arxiv_2610_25587.SigmaConfig.compatibleWithApprox_def`,
  `Papers.arxiv_2610_25587.SigmaConfig.compatibleWithApprox_iff`,
  `Papers.arxiv_2610_25587.SigmaConfig.compatibleWithApprox_self_iff`.
- `Papers.arxiv_2610_25587.IsTerminalAt`, `Papers.arxiv_2610_25587.isTerminalAt_def`,
  `Papers.arxiv_2610_25587.isTerminalAt_iff`,
  `Papers.arxiv_2610_25587.IsTerminalOn`, `Papers.arxiv_2610_25587.isTerminalOn_def`,
  `Papers.arxiv_2610_25587.isTerminalOn_iff`,
  `Papers.arxiv_2610_25587.terminalSet`, `Papers.arxiv_2610_25587.terminalSet_def`,
  `Papers.arxiv_2610_25587.mem_terminalSet_iff`,
  `Papers.arxiv_2610_25587.localTerminalSet`, `Papers.arxiv_2610_25587.localTerminalSet_def`,
  `Papers.arxiv_2610_25587.mem_localTerminalSet_iff`,
  `Papers.arxiv_2610_25587.localTerminalSet_subset_wordCylinder_prod`.
- `Papers.arxiv_2610_25587.terminalSet_section_independent`,
  `Papers.arxiv_2610_25587.isSectionIndependent_terminalSet_of_isTerminalOn`,
  `Papers.arxiv_2610_25587.isSectionIndependent_localTerminalSet_of_isTerminalOn`.
- `Papers.arxiv_2610_25587.terminalSet_hasUniformlyAnalyticSections`,
  `Papers.arxiv_2610_25587.localTerminalSet_hasUniformlyAnalyticSections`.
- `Papers.arxiv_2610_25587.exists_continuous_hom_gZero_of_fusionChain`.

## Source correspondence

- `uniformgzero.tex` (`arXiv:2610.25587`):
  - Section 3 definitions: `Approximation`, `baseApprox`, `eq_baseApprox_of_n_eq_zero`,
    `IsOneStepExtension`, `SigmaConfig`, `SigmaConfig.CompatibleWithSet`,
    `SigmaConfig.CompatibleWithApprox`, `IsTerminalAt`, `IsTerminalOn`, `terminalSet`,
    `localTerminalSet`.
  - `\label{generalizedgzero:terminal}`: `terminalSet_section_independent`,
    `isSectionIndependent_terminalSet_of_isTerminalOn`,
    `isSectionIndependent_localTerminalSet_of_isTerminalOn`.
  - `\label{generalizedgzero:uniformanalytic}`: `terminalSet_hasUniformlyAnalyticSections`,
    `localTerminalSet_hasUniformlyAnalyticSections`.
  - `\label{generalizedgzero:uniformfusion}`: `exists_continuous_hom_gZero_of_fusionChain`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set TopologicalSpace Topology

namespace Papers.arxiv_2610_25587

/-! ### Approximations and One-Step Extensions -/

section Approximations

/-- A finite approximation `a = (n, φ, ψ)` of stage `n : ℕ`, assigning words of length `n` in
`ℕ` to binary words of length `n` (via `φ`) and to pairs `(k, v)` with `k < n` and binary words
`v` of length `n - (k + 1)` (via `ψ`). -/
@[ext]
structure Approximation : Type where
  /-- Stage length `n` of the finite approximation. -/
  n : ℕ
  /-- Word assignment on binary words of length `n`. -/
  φ : {u : List Bool // u.length = n} → {w : List ℕ // w.length = n}
  /-- Word assignment for each edge index `k < n` on binary tails of length `n - (k + 1)`. -/
  ψ : ∀ k : Fin n, {v : List Bool // v.length = n - (k.1 + 1)} → {w : List ℕ // w.length = n}

/-- Extensionality for `Approximation` when `a.n = b.n`, avoiding heterogeneous equality. -/
theorem Approximation.ext_of_eq {a b : Approximation} (hn : a.n = b.n)
    (hφ : ∀ u : {u : List Bool // u.length = a.n},
      (a.φ u).1 = (b.φ ⟨u.1, u.2.trans hn⟩).1)
    (hψ : ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
      (a.ψ k v).1 =
        (b.ψ ⟨k.1, Nat.lt_of_lt_of_eq k.2 hn⟩
          ⟨v.1, v.2.trans (congrArg (fun m ↦ m - (k.1 + 1)) hn)⟩).1) :
    a = b := by
  rcases a with ⟨na, φa, ψa⟩
  rcases b with ⟨nb, φb, ψb⟩
  dsimp at hn
  subst hn
  congr 1
  · funext u
    exact Subtype.ext (hφ u)
  · funext k v
    exact Subtype.ext (hψ k v)

/-- The unique approximation `a₀` of stage `0`. -/
def baseApprox : Approximation where
  n := 0
  φ := fun _ ↦ ⟨[], rfl⟩
  ψ := fun k ↦ Fin.elim0 k

/-- Every approximation `a` with `a.n = 0` is equal to `baseApprox`. -/
theorem eq_baseApprox_of_n_eq_zero {a : Approximation} (ha : a.n = 0) : a = baseApprox := by
  refine Approximation.ext_of_eq ha (fun u ↦ ?_)
    (fun k _ ↦ Fin.elim0 ⟨k.1, Nat.lt_of_lt_of_eq k.2 ha⟩)
  exact List.length_eq_zero_iff.mp ((a.φ u).2.trans ha)

private def listLengthEquivFinFun (α : Type*) (m : ℕ) :
    {u : List α // u.length = m} ≃ (Fin m → α) where
  toFun u i := u.1[i.1]'(by rw [u.2]; exact i.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv u := by
    ext1
    exact List.ext_getElem (by simp [u.2]) fun i hi₁ _ ↦ by simp
  right_inv f := funext fun i ↦ by simp

private def approximationEquiv :
    Approximation ≃
      Σ n : ℕ,
        ({u : List Bool // u.length = n} → {w : List ℕ // w.length = n}) ×
        (∀ k : Fin n,
          {v : List Bool // v.length = n - (k.1 + 1)} → {w : List ℕ // w.length = n}) where
  toFun a := ⟨a.n, a.φ, a.ψ⟩
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv a := by cases a; rfl
  right_inv p := by rcases p with ⟨n, φ, ψ⟩; rfl

/-- Countability of `Approximation`, witnessed via finite-word encodings into `Fin n → Bool`. -/
instance instCountableApproximation : Countable Approximation := by
  let e : Approximation ≃
      Σ n : ℕ,
        ((Fin n → Bool) → {w : List ℕ // w.length = n}) ×
        (∀ k : Fin n, (Fin (n - (k.1 + 1)) → Bool) → {w : List ℕ // w.length = n}) :=
    approximationEquiv.trans
      (Equiv.sigmaCongrRight fun n ↦
        Equiv.prodCongr
          (Equiv.arrowCongr (listLengthEquivFinFun Bool n) (Equiv.refl _))
          (Equiv.piCongrRight fun k ↦
            Equiv.arrowCongr (listLengthEquivFinFun Bool (n - (k.1 + 1))) (Equiv.refl _)))
  exact Countable.of_equiv _ e.symm

/-- An approximation `b` is a **one-step extension** of `a` (`IsOneStepExtension a b`) if
`b.n = a.n + 1`, `(a.φ u).1 <+: (b.φ v).1` whenever `u.1 <+: v.1`, and
`(a.ψ k u).1 <+: (b.ψ k v).1` whenever `k < a.n` and `u.1 <+: v.1`. -/
def IsOneStepExtension (a b : Approximation) : Prop :=
  ∃ h : b.n = a.n + 1,
    (∀ (u : {u : List Bool // u.length = a.n})
       (v : {v : List Bool // v.length = b.n}),
      u.1 <+: v.1 → (a.φ u).1 <+: (b.φ v).1) ∧
    (∀ (k : Fin a.n)
       (u : {u : List Bool // u.length = a.n - (k.1 + 1)})
       (v : {v : List Bool // v.length = b.n - (k.1 + 1)}),
      u.1 <+: v.1 →
        (a.ψ k u).1 <+: (b.ψ ⟨k.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt k.2) h.symm⟩ v).1)

/-- Definitional unfolding of `IsOneStepExtension`. -/
lemma isOneStepExtension_def (a b : Approximation) :
    IsOneStepExtension a b =
      (∃ h : b.n = a.n + 1,
        (∀ (u : {u : List Bool // u.length = a.n})
           (v : {v : List Bool // v.length = b.n}),
          u.1 <+: v.1 → (a.φ u).1 <+: (b.φ v).1) ∧
        (∀ (k : Fin a.n)
           (u : {u : List Bool // u.length = a.n - (k.1 + 1)})
           (v : {v : List Bool // v.length = b.n - (k.1 + 1)}),
          u.1 <+: v.1 →
            (a.ψ k u).1 <+: (b.ψ ⟨k.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt k.2) h.symm⟩ v).1)) :=
  rfl

/-- Logical equivalence unfolding `IsOneStepExtension`. -/
@[simp, grind =]
theorem isOneStepExtension_iff {a b : Approximation} :
    IsOneStepExtension a b ↔
      ∃ h : b.n = a.n + 1,
        (∀ (u : {u : List Bool // u.length = a.n})
           (v : {v : List Bool // v.length = b.n}),
          u.1 <+: v.1 → (a.φ u).1 <+: (b.φ v).1) ∧
        (∀ (k : Fin a.n)
           (u : {u : List Bool // u.length = a.n - (k.1 + 1)})
           (v : {v : List Bool // v.length = b.n - (k.1 + 1)}),
          u.1 <+: v.1 →
            (a.ψ k u).1 <+: (b.ψ ⟨k.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt k.2) h.symm⟩ v).1) :=
  Iff.rfl

/-- If `b` is a one-step extension of `a`, then `b.n = a.n + 1`. -/
theorem IsOneStepExtension.n_eq {a b : Approximation} (h : IsOneStepExtension a b) :
    b.n = a.n + 1 :=
  h.1

/-- Prefix preservation on `φ` under a one-step extension. -/
theorem IsOneStepExtension.φ_prefix {a b : Approximation} (h : IsOneStepExtension a b)
    {u : {u : List Bool // u.length = a.n}} {v : {v : List Bool // v.length = b.n}}
    (huv : u.1 <+: v.1) : (a.φ u).1 <+: (b.φ v).1 :=
  h.2.1 u v huv

/-- Prefix preservation on `ψ` under a one-step extension. -/
theorem IsOneStepExtension.ψ_prefix {a b : Approximation} (h : IsOneStepExtension a b)
    (k : Fin a.n) {u : {u : List Bool // u.length = a.n - (k.1 + 1)}}
    {v : {v : List Bool // v.length = b.n - (k.1 + 1)}}
    (huv : u.1 <+: v.1) :
    (a.ψ k u).1 <+: (b.ψ ⟨k.1, Nat.lt_of_lt_of_eq (Nat.lt_succ_of_lt k.2) h.1.symm⟩ v).1 :=
  h.2.2 k u v huv

end Approximations

/-! ### $\sigma$-Configurations, Compatibility, and Terminality -/

section SigmaConfigurations

/-- A **`σ`-configuration** of stage `n` relative to `φ : C → (ℕ → K) × X` and
`ψ : D → (ℕ → K) × (X × X)` assigns sequences `φMap u` with `(σ, φMap u) ∈ C` and `ψMap k v`
with `(σ, ψMap k v) ∈ D`, mapping canonical $\mathbb{G}_0$-edges at `(k, v)` to the
corresponding `ψ`-edges. -/
@[ext]
structure SigmaConfig {K X : Type*} (C D : Set ((ℕ → K) × (ℕ → ℕ)))
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (n : ℕ) (σ : ℕ → K) : Type _ where
  /-- Baire-space sequence assignment on binary words of length `n`. -/
  φMap : {u : List Bool // u.length = n} → (ℕ → ℕ)
  /-- Baire-space sequence assignment for edge index `k < n` on tails of length `n - (k + 1)`. -/
  ψMap : ∀ k : Fin n, {v : List Bool // v.length = n - (k.1 + 1)} → (ℕ → ℕ)
  /-- Every `φMap` image lies in the vertical section `C_σ`. -/
  mem_C : ∀ u : {u : List Bool // u.length = n}, (σ, φMap u) ∈ C
  /-- Every `ψMap` image lies in the vertical section `D_σ`. -/
  mem_D : ∀ (k : Fin n) (v : {v : List Bool // v.length = n - (k.1 + 1)}), (σ, ψMap k v) ∈ D
  /-- Edge compatibility between `ψ` at `(k, v)` and `φ` on the $\mathbb{G}_0$-edge extensions. -/
  edge_eq :
    ∀ (k : Fin n) (v : {v : List Bool // v.length = n - (k.1 + 1)}),
      (ψ ⟨(σ, ψMap k v), mem_D k v⟩).2 =
        ((φ ⟨(σ, φMap ⟨TauCeti.canonicalWord k.1 ++ [false] ++ v.1, by
            simp only [List.length_append, TauCeti.length_canonicalWord, List.length_singleton,
              v.2]
            omega⟩), mem_C _⟩).2,
         (φ ⟨(σ, φMap ⟨TauCeti.canonicalWord k.1 ++ [true] ++ v.1, by
            simp only [List.length_append, TauCeti.length_canonicalWord, List.length_singleton,
              v.2]
            omega⟩), mem_C _⟩).2)

/-- Rewriting the binary word arguments of `SigmaConfig.edge_eq` by underlying list equality. -/
theorem SigmaConfig.edge_eq_of_eq {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    (γ : SigmaConfig C D φ ψ n σ)
    (k : Fin n) (v : {v : List Bool // v.length = n - (k.1 + 1)})
    {u₀ u₁ : {u : List Bool // u.length = n}}
    (hu₀ : u₀.1 = TauCeti.canonicalWord k.1 ++ [false] ++ v.1)
    (hu₁ : u₁.1 = TauCeti.canonicalWord k.1 ++ [true] ++ v.1) :
    (ψ ⟨(σ, γ.ψMap k v), γ.mem_D k v⟩).2 =
      ((φ ⟨(σ, γ.φMap u₀), γ.mem_C u₀⟩).2, (φ ⟨(σ, γ.φMap u₁), γ.mem_C u₁⟩).2) := by
  have h0 : u₀ = ⟨TauCeti.canonicalWord k.1 ++ [false] ++ v.1, by
      simp only [List.length_append, TauCeti.length_canonicalWord, List.length_singleton, v.2]
      omega⟩ := Subtype.ext hu₀
  have h1 : u₁ = ⟨TauCeti.canonicalWord k.1 ++ [true] ++ v.1, by
      simp only [List.length_append, TauCeti.length_canonicalWord, List.length_singleton, v.2]
      omega⟩ := Subtype.ext hu₁
  rw [h0, h1]
  exact γ.edge_eq k v

/-- A `σ`-configuration `γ` is **compatible with `Y : Set X`** if every `φ`-image point of `γ`
belongs to `Y`. -/
def SigmaConfig.CompatibleWithSet {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    (γ : SigmaConfig C D φ ψ n σ) (Y : Set X) : Prop :=
  ∀ u : {u : List Bool // u.length = n}, (φ ⟨(σ, γ.φMap u), γ.mem_C u⟩).2 ∈ Y

/-- Definitional unfolding of `SigmaConfig.CompatibleWithSet`. -/
lemma SigmaConfig.compatibleWithSet_def {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    (γ : SigmaConfig C D φ ψ n σ) (Y : Set X) :
    γ.CompatibleWithSet Y =
      ∀ u : {u : List Bool // u.length = n}, (φ ⟨(σ, γ.φMap u), γ.mem_C u⟩).2 ∈ Y :=
  rfl

/-- Elementwise characterization of `SigmaConfig.CompatibleWithSet`. -/
@[simp, grind =]
theorem SigmaConfig.compatibleWithSet_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    {γ : SigmaConfig C D φ ψ n σ} {Y : Set X} :
    γ.CompatibleWithSet Y ↔
      ∀ u : {u : List Bool // u.length = n}, (φ ⟨(σ, γ.φMap u), γ.mem_C u⟩).2 ∈ Y :=
  Iff.rfl

/-- A `σ`-configuration `γ` of stage `n` is **compatible with an approximation `a`** if
`n = a.n` and every infinite sequence `γ.φMap u` (respectively `γ.ψMap k v`) extends the
finite word `(a.φ u).1` (respectively `(a.ψ k v).1`). -/
def SigmaConfig.CompatibleWithApprox {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    (γ : SigmaConfig C D φ ψ n σ) (a : Approximation) : Prop :=
  ∃ h : n = a.n,
    (∀ u : {u : List Bool // u.length = a.n},
      γ.φMap ⟨u.1, u.2.trans h.symm⟩ ∈ PiNat.wordCylinder (a.φ u).1) ∧
    (∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
      γ.ψMap ⟨k.1, Nat.lt_of_lt_of_eq k.2 h.symm⟩
        ⟨v.1, v.2.trans (congrArg (fun m ↦ m - (k.1 + 1)) h.symm)⟩ ∈
        PiNat.wordCylinder (a.ψ k v).1)

/-- Definitional unfolding of `SigmaConfig.CompatibleWithApprox`. -/
lemma SigmaConfig.compatibleWithApprox_def {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    (γ : SigmaConfig C D φ ψ n σ) (a : Approximation) :
    γ.CompatibleWithApprox a =
      (∃ h : n = a.n,
        (∀ u : {u : List Bool // u.length = a.n},
          γ.φMap ⟨u.1, u.2.trans h.symm⟩ ∈ PiNat.wordCylinder (a.φ u).1) ∧
        (∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
          γ.ψMap ⟨k.1, Nat.lt_of_lt_of_eq k.2 h.symm⟩
            ⟨v.1, v.2.trans (congrArg (fun m ↦ m - (k.1 + 1)) h.symm)⟩ ∈
            PiNat.wordCylinder (a.ψ k v).1)) :=
  rfl

/-- Logical equivalence unfolding `SigmaConfig.CompatibleWithApprox`. -/
@[simp, grind =]
theorem SigmaConfig.compatibleWithApprox_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {n : ℕ} {σ : ℕ → K}
    {γ : SigmaConfig C D φ ψ n σ} {a : Approximation} :
    γ.CompatibleWithApprox a ↔
      ∃ h : n = a.n,
        (∀ u : {u : List Bool // u.length = a.n},
          γ.φMap ⟨u.1, u.2.trans h.symm⟩ ∈ PiNat.wordCylinder (a.φ u).1) ∧
        (∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
          γ.ψMap ⟨k.1, Nat.lt_of_lt_of_eq k.2 h.symm⟩
            ⟨v.1, v.2.trans (congrArg (fun m ↦ m - (k.1 + 1)) h.symm)⟩ ∈
            PiNat.wordCylinder (a.ψ k v).1) :=
  Iff.rfl

/-- Characterization of `SigmaConfig.CompatibleWithApprox` when the stage is `a.n`. -/
theorem SigmaConfig.compatibleWithApprox_self_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {σ : ℕ → K}
    {a : Approximation} {γ : SigmaConfig C D φ ψ a.n σ} :
    γ.CompatibleWithApprox a ↔
      (∀ u : {u : List Bool // u.length = a.n},
        γ.φMap u ∈ PiNat.wordCylinder (a.φ u).1) ∧
      (∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
        γ.ψMap k v ∈ PiNat.wordCylinder (a.ψ k v).1) :=
  ⟨fun ⟨_, hφ, hψ⟩ ↦ ⟨hφ, hψ⟩, fun ⟨hφ, hψ⟩ ↦ ⟨rfl, hφ, hψ⟩⟩

/-- Constructor for `SigmaConfig.CompatibleWithApprox` when the stage is `a.n`. -/
theorem SigmaConfig.compatibleWithApprox_of_self {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {σ : ℕ → K}
    {a : Approximation} {γ : SigmaConfig C D φ ψ a.n σ}
    (hφ : ∀ u : {u : List Bool // u.length = a.n},
      γ.φMap u ∈ PiNat.wordCylinder (a.φ u).1)
    (hψ : ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
      γ.ψMap k v ∈ PiNat.wordCylinder (a.ψ k v).1) :
    γ.CompatibleWithApprox a :=
  ⟨rfl, hφ, hψ⟩

private def SigmaConfig.castStage {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)} {m n : ℕ} {σ : ℕ → K}
    (h : m = n) (γ : SigmaConfig C D φ ψ m σ) : SigmaConfig C D φ ψ n σ where
  φMap u := γ.φMap ⟨u.1, u.2.trans h.symm⟩
  ψMap k v :=
    γ.ψMap ⟨k.1, Nat.lt_of_lt_of_eq k.2 h.symm⟩
      ⟨v.1, v.2.trans (congrArg (fun r ↦ r - (k.1 + 1)) h.symm)⟩
  mem_C _ := γ.mem_C _
  mem_D _ _ := γ.mem_D _ _
  edge_eq k v :=
    γ.edge_eq ⟨k.1, Nat.lt_of_lt_of_eq k.2 h.symm⟩
      ⟨v.1, v.2.trans (congrArg (fun r ↦ r - (k.1 + 1)) h.symm)⟩

/-- An approximation `a` is **`Z`-terminal at `σ`** (`IsTerminalAt φ ψ a Z σ`) if no
`σ`-configuration is compatible with a one-step extension of `a` and `{x : X | (σ, x) ∈ Z}`. -/
def IsTerminalAt {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (a : Approximation) (Z : Set ((ℕ → K) × X)) (σ : ℕ → K) : Prop :=
  ¬ ∃ (b : Approximation) (γ : SigmaConfig C D φ ψ b.n σ),
    IsOneStepExtension a b ∧
    γ.CompatibleWithApprox b ∧
    γ.CompatibleWithSet {x : X | (σ, x) ∈ Z}

/-- Definitional unfolding of `IsTerminalAt`. -/
lemma isTerminalAt_def {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (a : Approximation) (Z : Set ((ℕ → K) × X)) (σ : ℕ → K) :
    IsTerminalAt φ ψ a Z σ =
      ¬ ∃ (b : Approximation) (γ : SigmaConfig C D φ ψ b.n σ),
        IsOneStepExtension a b ∧
        γ.CompatibleWithApprox b ∧
        γ.CompatibleWithSet {x : X | (σ, x) ∈ Z} :=
  rfl

/-- Logical equivalence unfolding `IsTerminalAt`. -/
@[simp, grind =]
theorem isTerminalAt_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    {a : Approximation} {Z : Set ((ℕ → K) × X)} {σ : ℕ → K} :
    IsTerminalAt φ ψ a Z σ ↔
      ∀ (b : Approximation) (γ : SigmaConfig C D φ ψ b.n σ),
        IsOneStepExtension a b →
        γ.CompatibleWithApprox b →
        γ.CompatibleWithSet {x : X | (σ, x) ∈ Z} → False := by
  rw [isTerminalAt_def]
  push Not
  rfl

/-- Witness extraction when `a` is not `Z`-terminal at `σ`. -/
theorem exists_of_not_isTerminalAt {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    {a : Approximation} {Z : Set ((ℕ → K) × X)} {σ : ℕ → K}
    (hnot : ¬ IsTerminalAt φ ψ a Z σ) :
    ∃ (b : Approximation) (γ : SigmaConfig C D φ ψ b.n σ),
      IsOneStepExtension a b ∧
      γ.CompatibleWithApprox b ∧
      γ.CompatibleWithSet {x : X | (σ, x) ∈ Z} :=
  not_not.mp hnot

/-- Contradiction helper for `IsTerminalAt` at any stage `n`. -/
theorem IsTerminalAt.false_of_compatible {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    {a b : Approximation} {Z : Set ((ℕ → K) × X)} {σ : ℕ → K}
    (hterm : IsTerminalAt φ ψ a Z σ) (hab : IsOneStepExtension a b)
    {n : ℕ} (γ : SigmaConfig C D φ ψ n σ)
    (hγb : γ.CompatibleWithApprox b) (hγZ : γ.CompatibleWithSet {x : X | (σ, x) ∈ Z}) :
    False := by
  obtain ⟨hn, hφ, hψ⟩ := hγb
  exact isTerminalAt_iff.mp hterm b (γ.castStage hn) hab ⟨rfl, hφ, hψ⟩
    (fun u ↦ hγZ ⟨u.1, u.2.trans hn.symm⟩)

/-- An approximation `a` is **`Z`-terminal on `U`** (`IsTerminalOn φ ψ a Z U`) if `a` is
`Z`-terminal at every `σ ∈ U`. -/
def IsTerminalOn {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (a : Approximation) (Z : Set ((ℕ → K) × X)) (U : Set (ℕ → K)) : Prop :=
  ∀ σ ∈ U, IsTerminalAt φ ψ a Z σ

/-- Definitional unfolding of `IsTerminalOn`. -/
lemma isTerminalOn_def {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (a : Approximation) (Z : Set ((ℕ → K) × X)) (U : Set (ℕ → K)) :
    IsTerminalOn φ ψ a Z U = ∀ σ ∈ U, IsTerminalAt φ ψ a Z σ :=
  rfl

/-- Logical equivalence unfolding `IsTerminalOn`. -/
@[simp, grind =]
theorem isTerminalOn_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    {a : Approximation} {Z : Set ((ℕ → K) × X)} {U : Set (ℕ → K)} :
    IsTerminalOn φ ψ a Z U ↔ ∀ σ ∈ U, IsTerminalAt φ ψ a Z σ :=
  Iff.rfl

/-- The terminal set `A(a, Z) ⊆ (ℕ → K) × X`, consisting of pairs `(σ, x)` where
`x = (φ (σ, γ.φMap s_{a.n})).2` for some `σ`-configuration `γ` compatible with `a` and
`{y : X | (σ, y) ∈ Z}`. -/
def terminalSet {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (a : Approximation) (Z : Set ((ℕ → K) × X)) : Set ((ℕ → K) × X) :=
  {p : (ℕ → K) × X |
    ∃ γ : SigmaConfig C D φ ψ a.n p.1,
      γ.CompatibleWithApprox a ∧
      γ.CompatibleWithSet {x : X | (p.1, x) ∈ Z} ∧
      (φ ⟨(p.1, γ.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
        γ.mem_C _⟩).2 = p.2}

/-- Definitional unfolding of `terminalSet`. -/
lemma terminalSet_def {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (a : Approximation) (Z : Set ((ℕ → K) × X)) :
    terminalSet φ ψ a Z =
      {p : (ℕ → K) × X |
        ∃ γ : SigmaConfig C D φ ψ a.n p.1,
          γ.CompatibleWithApprox a ∧
          γ.CompatibleWithSet {x : X | (p.1, x) ∈ Z} ∧
          (φ ⟨(p.1, γ.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
            γ.mem_C _⟩).2 = p.2} :=
  rfl

/-- Membership characterization for `terminalSet`. -/
@[simp, grind =]
theorem mem_terminalSet_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    {a : Approximation} {Z : Set ((ℕ → K) × X)} {p : (ℕ → K) × X} :
    p ∈ terminalSet φ ψ a Z ↔
      ∃ γ : SigmaConfig C D φ ψ a.n p.1,
        γ.CompatibleWithApprox a ∧
        γ.CompatibleWithSet {y : X | (p.1, y) ∈ Z} ∧
        (φ ⟨(p.1, γ.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
          γ.mem_C _⟩).2 = p.2 :=
  Iff.rfl

/-- The localized terminal set `A_s(a, Z) = A(a, Z) ∩ (PiNat.wordCylinder s ×ˢ Set.univ)`. -/
def localTerminalSet {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (s : List K) (a : Approximation) (Z : Set ((ℕ → K) × X)) : Set ((ℕ → K) × X) :=
  terminalSet φ ψ a Z ∩ (PiNat.wordCylinder s ×ˢ (Set.univ : Set X))

/-- Definitional unfolding of `localTerminalSet`. -/
lemma localTerminalSet_def {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (s : List K) (a : Approximation) (Z : Set ((ℕ → K) × X)) :
    localTerminalSet φ ψ s a Z =
      terminalSet φ ψ a Z ∩ (PiNat.wordCylinder s ×ˢ (Set.univ : Set X)) :=
  rfl

/-- Membership characterization for `localTerminalSet`. -/
@[simp, grind =]
theorem mem_localTerminalSet_iff {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    {s : List K} {a : Approximation} {Z : Set ((ℕ → K) × X)} {p : (ℕ → K) × X} :
    p ∈ localTerminalSet φ ψ s a Z ↔
      p ∈ terminalSet φ ψ a Z ∧ p.1 ∈ PiNat.wordCylinder s := by
  simp [localTerminalSet_def]

/-- Every localized terminal set `localTerminalSet φ ψ s a Z` is contained in
`PiNat.wordCylinder s ×ˢ Set.univ`. -/
theorem localTerminalSet_subset_wordCylinder_prod {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    (φ : C → (ℕ → K) × X) (ψ : D → (ℕ → K) × (X × X))
    (s : List K) (a : Approximation) (Z : Set ((ℕ → K) × X)) :
    localTerminalSet φ ψ s a Z ⊆ PiNat.wordCylinder s ×ˢ (Set.univ : Set X) :=
  Set.inter_subset_right

end SigmaConfigurations

/-! ### Lemma 3.1: Independence of Terminal Sections -/

section TerminalIndependence

private lemma mem_wordCylinder_append_singleton {w : List ℕ} {α : ℕ → ℕ}
    (h : α ∈ PiNat.wordCylinder w) :
    α ∈ PiNat.wordCylinder (w ++ [α w.length]) := by
  rw [PiNat.mem_wordCylinder_iff] at h ⊢
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
  · rw [List.getElem_append_left hilt, h i hilt]
  · simp

private lemma take_canonicalWord_append_singleton_append {n k : ℕ} (hk : k < n) (bit : Bool)
    {v : List Bool} :
    (TauCeti.canonicalWord k ++ [bit] ++ v).take n =
      TauCeti.canonicalWord k ++ [bit] ++ v.take (n - (k + 1)) := by
  have hlen : (TauCeti.canonicalWord k ++ [bit]).length = k + 1 := by
    simp [TauCeti.length_canonicalWord]
  rw [List.take_append, hlen, List.take_of_length_le (by omega)]

private lemma getElem_canonicalWord_append_singleton_append {n k : ℕ} (hk : k < n) (bit : Bool)
    {v : List Bool} (hv : v.length = (n + 1) - (k + 1))
    (hbound : n < (TauCeti.canonicalWord k ++ [bit] ++ v).length) :
    (TauCeti.canonicalWord k ++ [bit] ++ v)[n]'hbound =
      v[n - (k + 1)]'(by rw [hv]; omega) := by
  have hlen : (TauCeti.canonicalWord k ++ [bit]).length = k + 1 := by
    simp [TauCeti.length_canonicalWord]
  rw [List.getElem_append_right (by omega)]
  congr 1
  omega

private def canonicalWordBranch (n : ℕ) (k : Fin n) (bit : Bool)
    (v : {v : List Bool // v.length = n - (k.1 + 1)}) :
    {u : List Bool // u.length = n} :=
  ⟨TauCeti.canonicalWord k.1 ++ [bit] ++ v.1, by
    simp only [List.length_append, TauCeti.length_canonicalWord, List.length_singleton, v.2]
    omega⟩

private lemma take_canonicalWord_append_singleton_self (k : ℕ) (bit : Bool) :
    (TauCeti.canonicalWord k ++ [bit]).take k = TauCeti.canonicalWord k := by
  conv_lhs => arg 1; rw [← TauCeti.length_canonicalWord k]
  exact List.take_left

private lemma getElem_canonicalWord_append_singleton_self (k : ℕ) (bit : Bool)
    (hbound : k < (TauCeti.canonicalWord k ++ [bit]).length) :
    (TauCeti.canonicalWord k ++ [bit])[k]'hbound = bit := by
  have hlen : (TauCeti.canonicalWord k).length = k := TauCeti.length_canonicalWord k
  simp [hlen]

/-- If `ψ : D → (ℕ → K) × (X × X)` is parameter-preserving with `Set.range ψ = G` and `a` is
`Z`-terminal at `σ`, then the vertical section `{x : X | (σ, x) ∈ terminalSet φ ψ a Z}` is
`{p : X × X | (σ, p) ∈ G}`-independent. -/
theorem terminalSet_section_independent
    {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    (hψ_pp : IsParameterPreserving ψ) {G : Set ((ℕ → K) × (X × X))}
    (hG : Set.range ψ = G) {a : Approximation} {Z : Set ((ℕ → K) × X)}
    {σ : ℕ → K} (hterm : IsTerminalAt φ ψ a Z σ) :
    SetRel.IsIndependent {p : X × X | (σ, p) ∈ G}
      {x : X | (σ, x) ∈ terminalSet φ ψ a Z} := by
  rw [SetRel.isIndependent_iff]
  intro x₀ hx₀ x₁ hx₁ hx₀₁
  obtain ⟨γ₀, hγ₀a, hγ₀Z, hγ₀val⟩ := mem_terminalSet_iff.mp hx₀
  obtain ⟨γ₁, hγ₁a, hγ₁Z, hγ₁val⟩ := mem_terminalSet_iff.mp hx₁
  obtain ⟨d, hd_eq⟩ := hG ▸ hx₀₁
  have hd_fst : d.1.1 = σ := by
    have h1 := congrArg Prod.fst hd_eq
    rwa [hψ_pp d] at h1
  let β : ℕ → ℕ := d.1.2
  have hβ_eq : (σ, β) = d.1 := Prod.ext hd_fst.symm rfl
  have hβ_D : (σ, β) ∈ D := hβ_eq ▸ d.2
  have hψβ_snd : (ψ ⟨(σ, β), hβ_D⟩).2 = (x₀, x₁) := by
    have hsub : (⟨(σ, β), hβ_D⟩ : D) = d := Subtype.ext hβ_eq
    rw [hsub, hd_eq]
  let uInit : {u : List Bool // u.length = a.n + 1} → {w : List Bool // w.length = a.n} :=
    fun u ↦ ⟨u.1.take a.n, by simp [u.2]⟩
  let φMapB : {u : List Bool // u.length = a.n + 1} → (ℕ → ℕ) := fun u ↦
    if u.1[a.n]'(by omega) then γ₁.φMap (uInit u) else γ₀.φMap (uInit u)
  have hmem_C : ∀ u : {u : List Bool // u.length = a.n + 1}, (σ, φMapB u) ∈ C := by
    intro u
    dsimp only [φMapB]
    split_ifs <;> [exact γ₁.mem_C (uInit u); exact γ₀.mem_C (uInit u)]
  let vInit :
      ∀ k : Fin (a.n + 1), k.1 < a.n →
        {v : List Bool // v.length = (a.n + 1) - (k.1 + 1)} →
        {w : List Bool // w.length = a.n - (k.1 + 1)} :=
    fun k hk v ↦ ⟨v.1.take (a.n - (k.1 + 1)), by simp [v.2]; omega⟩
  let ψMapB :
      ∀ k : Fin (a.n + 1), {v : List Bool // v.length = (a.n + 1) - (k.1 + 1)} → (ℕ → ℕ) :=
    fun k v ↦
      if hk : k.1 < a.n then
        if v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) then
          γ₁.ψMap ⟨k.1, hk⟩ (vInit k hk v)
        else
          γ₀.ψMap ⟨k.1, hk⟩ (vInit k hk v)
      else β
  have hmem_D :
      ∀ (k : Fin (a.n + 1)) (v : {v : List Bool // v.length = (a.n + 1) - (k.1 + 1)}),
        (σ, ψMapB k v) ∈ D := by
    intro k v
    dsimp only [ψMapB]
    split_ifs <;> [exact γ₁.mem_D _ _; exact γ₀.mem_D _ _; exact hβ_D]
  have hedge :
      ∀ (k : Fin (a.n + 1)) (v : {v : List Bool // v.length = (a.n + 1) - (k.1 + 1)}),
        (ψ ⟨(σ, ψMapB k v), hmem_D k v⟩).2 =
          ((φ ⟨(σ, φMapB (canonicalWordBranch (a.n + 1) k false v)), hmem_C _⟩).2,
           (φ ⟨(σ, φMapB (canonicalWordBranch (a.n + 1) k true v)), hmem_C _⟩).2) := by
    intro k v
    let uF := canonicalWordBranch (a.n + 1) k false v
    let uT := canonicalWordBranch (a.n + 1) k true v
    by_cases hk : k.1 < a.n
    · have huF_bit : uF.1[a.n]'(by omega) = v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) :=
        getElem_canonicalWord_append_singleton_append hk false v.2 _
      have huT_bit : uT.1[a.n]'(by omega) = v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) :=
        getElem_canonicalWord_append_singleton_append hk true v.2 _
      have huF_init : uInit uF = canonicalWordBranch a.n ⟨k.1, hk⟩ false (vInit k hk v) :=
        Subtype.ext (take_canonicalWord_append_singleton_append hk false)
      have huT_init : uInit uT = canonicalWordBranch a.n ⟨k.1, hk⟩ true (vInit k hk v) :=
        Subtype.ext (take_canonicalWord_append_singleton_append hk true)
      have hψ_sub : (⟨(σ, ψMapB k v), hmem_D k v⟩ : D) =
          if v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) then
            ⟨(σ, γ₁.ψMap ⟨k.1, hk⟩ (vInit k hk v)), γ₁.mem_D ⟨k.1, hk⟩ (vInit k hk v)⟩
          else
            ⟨(σ, γ₀.ψMap ⟨k.1, hk⟩ (vInit k hk v)), γ₀.mem_D ⟨k.1, hk⟩ (vInit k hk v)⟩ := by
        split_ifs with hbit <;> exact Subtype.ext (by simp [ψMapB, hk, hbit])
      have hφF_sub : (⟨(σ, φMapB uF), hmem_C uF⟩ : C) =
          if v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) then
            ⟨(σ, γ₁.φMap (uInit uF)), γ₁.mem_C (uInit uF)⟩
          else
            ⟨(σ, γ₀.φMap (uInit uF)), γ₀.mem_C (uInit uF)⟩ := by
        split_ifs with hbit <;> exact Subtype.ext (by simp [φMapB, huF_bit, hbit])
      have hφT_sub : (⟨(σ, φMapB uT), hmem_C uT⟩ : C) =
          if v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) then
            ⟨(σ, γ₁.φMap (uInit uT)), γ₁.mem_C (uInit uT)⟩
          else
            ⟨(σ, γ₀.φMap (uInit uT)), γ₀.mem_C (uInit uT)⟩ := by
        split_ifs with hbit <;> exact Subtype.ext (by simp [φMapB, huT_bit, hbit])
      change (ψ ⟨(σ, ψMapB k v), hmem_D k v⟩).2 =
        ((φ ⟨(σ, φMapB uF), hmem_C uF⟩).2, (φ ⟨(σ, φMapB uT), hmem_C uT⟩).2)
      rw [hψ_sub, hφF_sub, hφT_sub]
      cases hbit : v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [huF_init, huT_init]
        exact γ₀.edge_eq ⟨k.1, hk⟩ (vInit k hk v)
      · simp only [↓reduceIte]
        rw [huF_init, huT_init]
        exact γ₁.edge_eq ⟨k.1, hk⟩ (vInit k hk v)
    · have hkn : k.1 = a.n := by omega
      have hv_nil : v.1 = [] := List.length_eq_zero_iff.mp (by rw [v.2, hkn]; omega)
      have hψ_sub : (⟨(σ, ψMapB k v), hmem_D k v⟩ : D) = ⟨(σ, β), hβ_D⟩ :=
        Subtype.ext (by simp [ψMapB, hk])
      have huF_eq : uF.1 = TauCeti.canonicalWord a.n ++ [false] := by
        simp [uF, canonicalWordBranch, hkn, hv_nil]
      have huT_eq : uT.1 = TauCeti.canonicalWord a.n ++ [true] := by
        simp [uT, canonicalWordBranch, hkn, hv_nil]
      have huF_bit : uF.1[a.n]'(by omega) = false := by
        have hb : a.n < (TauCeti.canonicalWord a.n ++ [false]).length := by
          simp [TauCeti.length_canonicalWord]
        exact (List.getElem_of_eq huF_eq (by omega)).trans
          (getElem_canonicalWord_append_singleton_self a.n false hb)
      have huT_bit : uT.1[a.n]'(by omega) = true := by
        have hb : a.n < (TauCeti.canonicalWord a.n ++ [true]).length := by
          simp [TauCeti.length_canonicalWord]
        exact (List.getElem_of_eq huT_eq (by omega)).trans
          (getElem_canonicalWord_append_singleton_self a.n true hb)
      have huF_init :
          uInit uF = ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩ :=
        Subtype.ext (by dsimp [uInit]; rw [huF_eq, take_canonicalWord_append_singleton_self])
      have huT_init :
          uInit uT = ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩ :=
        Subtype.ext (by dsimp [uInit]; rw [huT_eq, take_canonicalWord_append_singleton_self])
      have hφF_sub : (⟨(σ, φMapB uF), hmem_C uF⟩ : C) =
          ⟨(σ, γ₀.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
            γ₀.mem_C _⟩ :=
        Subtype.ext (by simp [φMapB, huF_bit, huF_init])
      have hφT_sub : (⟨(σ, φMapB uT), hmem_C uT⟩ : C) =
          ⟨(σ, γ₁.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
            γ₁.mem_C _⟩ :=
        Subtype.ext (by simp [φMapB, huT_bit, huT_init])
      change (ψ ⟨(σ, ψMapB k v), hmem_D k v⟩).2 =
        ((φ ⟨(σ, φMapB uF), hmem_C uF⟩).2, (φ ⟨(σ, φMapB uT), hmem_C uT⟩).2)
      rw [hψ_sub, hψβ_snd, hφF_sub, hφT_sub, hγ₀val, hγ₁val]
  let γB : SigmaConfig C D φ ψ (a.n + 1) σ :=
    { φMap := φMapB
      ψMap := ψMapB
      mem_C := hmem_C
      mem_D := hmem_D
      edge_eq := hedge }
  let b : Approximation :=
    { n := a.n + 1
      φ := fun u ↦
        if hbit : u.1[a.n]'(by omega) then
          ⟨(a.φ (uInit u)).1 ++ [(γ₁.φMap (uInit u)) a.n], by
            simp [(a.φ (uInit u)).2]⟩
        else
          ⟨(a.φ (uInit u)).1 ++ [(γ₀.φMap (uInit u)) a.n], by
            simp [(a.φ (uInit u)).2]⟩
      ψ := fun k v ↦
        if hk : k.1 < a.n then
          if hbit : v.1[a.n - (k.1 + 1)]'(by rw [v.2]; omega) then
            ⟨(a.ψ ⟨k.1, hk⟩ (vInit k hk v)).1 ++
              [(γ₁.ψMap ⟨k.1, hk⟩ (vInit k hk v)) a.n], by
              simp [(a.ψ ⟨k.1, hk⟩ (vInit k hk v)).2]⟩
          else
            ⟨(a.ψ ⟨k.1, hk⟩ (vInit k hk v)).1 ++
              [(γ₀.ψMap ⟨k.1, hk⟩ (vInit k hk v)) a.n], by
              simp [(a.ψ ⟨k.1, hk⟩ (vInit k hk v)).2]⟩
        else
          ⟨List.ofFn (fun i : Fin (a.n + 1) ↦ β i), List.length_ofFn⟩ }
  have hab : IsOneStepExtension a b := by
    refine ⟨rfl, fun u v huv ↦ ?_, fun k u v huv ↦ ?_⟩
    · have hu_eq : u = uInit v := Subtype.ext (by rw [List.prefix_iff_eq_take.mp huv, u.2])
      subst hu_eq
      dsimp only [b]
      split_ifs <;> exact List.prefix_append _ _
    · have hk : k.1 < a.n := k.2
      have hu_eq : u = vInit ⟨k.1, Nat.lt_succ_of_lt hk⟩ hk v :=
        Subtype.ext (by rw [List.prefix_iff_eq_take.mp huv, u.2])
      subst hu_eq
      dsimp only [b]
      rw [dite_eq_left hk]
      split_ifs <;> exact List.prefix_append _ _
  have hγBa : γB.CompatibleWithApprox b := by
    obtain ⟨hγ₀φ, hγ₀ψ⟩ := SigmaConfig.compatibleWithApprox_self_iff.mp hγ₀a
    obtain ⟨hγ₁φ, hγ₁ψ⟩ := SigmaConfig.compatibleWithApprox_self_iff.mp hγ₁a
    refine ⟨rfl, fun u ↦ ?_, fun k v ↦ ?_⟩
    · dsimp only [b, γB, φMapB]
      split_ifs with hbit
      · simpa [(a.φ (uInit u)).2] using mem_wordCylinder_append_singleton (hγ₁φ (uInit u))
      · simpa [(a.φ (uInit u)).2] using mem_wordCylinder_append_singleton (hγ₀φ (uInit u))
    · dsimp only [b, γB, ψMapB]
      by_cases hk : k.1 < a.n
      · rw [dite_eq_left hk, dite_eq_left hk]
        split_ifs with hbit
        · simpa [(a.ψ ⟨k.1, hk⟩ (vInit k hk v)).2] using
            mem_wordCylinder_append_singleton (hγ₁ψ ⟨k.1, hk⟩ (vInit k hk v))
        · simpa [(a.ψ ⟨k.1, hk⟩ (vInit k hk v)).2] using
            mem_wordCylinder_append_singleton (hγ₀ψ ⟨k.1, hk⟩ (vInit k hk v))
      · rw [dite_eq_right hk, dite_eq_right hk]
        rw [PiNat.mem_wordCylinder_iff]
        intro i hi
        simp only [List.length_ofFn] at hi
        rw [List.getElem_ofFn]
  have hγBZ : γB.CompatibleWithSet {x : X | (σ, x) ∈ Z} := by
    intro u
    dsimp only [γB, φMapB]
    split_ifs
    · exact hγ₁Z (uInit u)
    · exact hγ₀Z (uInit u)
  exact hterm.false_of_compatible hab γB hγBa hγBZ

/-- If `ψ : D → (ℕ → K) × (X × X)` is parameter-preserving with `Set.range ψ = G` and `a` is
`Z`-terminal on `U`, then `terminalSet φ ψ a Z ∩ (U ×ˢ Set.univ)` is `G`-section-independent. -/
theorem isSectionIndependent_terminalSet_of_isTerminalOn
    {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    (hψ_pp : IsParameterPreserving ψ) {G : Set ((ℕ → K) × (X × X))}
    (hG : Set.range ψ = G) {a : Approximation} {Z : Set ((ℕ → K) × X)}
    {U : Set (ℕ → K)} (hterm : IsTerminalOn φ ψ a Z U) :
    IsSectionIndependent G (terminalSet φ ψ a Z ∩ (U ×ˢ (Set.univ : Set X))) := by
  rw [isSectionIndependent_iff]
  intro σ x₀ x₁ hx₀ hx₁ hGmem
  exact SetRel.isIndependent_iff.mp
    (terminalSet_section_independent hψ_pp hG (hterm σ hx₀.2.1)) hx₀.1 hx₁.1 hGmem

/-- If `ψ : D → (ℕ → K) × (X × X)` is parameter-preserving with `Set.range ψ = G` and `a` is
`Z`-terminal on `PiNat.wordCylinder s`, then `localTerminalSet φ ψ s a Z` is
`G`-section-independent. -/
theorem isSectionIndependent_localTerminalSet_of_isTerminalOn
    {K X : Type*} {C D : Set ((ℕ → K) × (ℕ → ℕ))}
    {φ : C → (ℕ → K) × X} {ψ : D → (ℕ → K) × (X × X)}
    (hψ_pp : IsParameterPreserving ψ) {G : Set ((ℕ → K) × (X × X))}
    (hG : Set.range ψ = G) (s : List K) {a : Approximation} {Z : Set ((ℕ → K) × X)}
    (hterm : IsTerminalOn φ ψ a Z (PiNat.wordCylinder s)) :
    IsSectionIndependent G (localTerminalSet φ ψ s a Z) :=
  isSectionIndependent_terminalSet_of_isTerminalOn hψ_pp hG hterm

end TerminalIndependence

/-! ### Lemma 3.2: Uniformly Analytic Sections of Terminal Sets -/

section TerminalUniformAnalytic

private abbrev ConfigCodeIndex (n : ℕ) : Type :=
  {u : List Bool // u.length = n} ⊕
    Σ k : Fin n, {v : List Bool // v.length = n - (k.1 + 1)}

private def encodeConfigSeq (n : ℕ) [Encodable (ConfigCodeIndex n)] :
    (ConfigCodeIndex n → (ℕ → ℕ)) → (ℕ → ℕ) :=
  fun f ↦
    Descriptive.bairePiHomeomorph fun m ↦
      match Encodable.decode (α := ConfigCodeIndex n) m with
      | some i => f i
      | none => fun _ ↦ 0

private def decodeConfigSeq (n : ℕ) [Encodable (ConfigCodeIndex n)] :
    (ℕ → ℕ) → (ConfigCodeIndex n → (ℕ → ℕ)) :=
  fun α i ↦ Descriptive.bairePiHomeomorph.symm α (Encodable.encode i)

private lemma decodeConfigSeq_encodeConfigSeq (n : ℕ) [Encodable (ConfigCodeIndex n)]
    (f : ConfigCodeIndex n → (ℕ → ℕ)) :
    decodeConfigSeq n (encodeConfigSeq n f) = f := by
  ext i j
  simp [decodeConfigSeq, encodeConfigSeq, Encodable.encodek]

private lemma continuous_encodeConfigSeq (n : ℕ) [Encodable (ConfigCodeIndex n)] :
    Continuous (encodeConfigSeq n) := by
  refine Descriptive.bairePiHomeomorph.continuous.comp (continuous_pi fun m ↦ ?_)
  cases Encodable.decode (α := ConfigCodeIndex n) m with
  | some i => exact continuous_apply i
  | none => exact continuous_const

private lemma continuous_decodeConfigSeq (n : ℕ) [Encodable (ConfigCodeIndex n)] :
    Continuous (decodeConfigSeq n) :=
  continuous_pi fun i ↦
    (continuous_apply (Encodable.encode i)).comp Descriptive.bairePiHomeomorph.symm.continuous

/-- **Uniformly analytic sections of terminal sets**: if `K` is discrete, `X` is Hausdorff,
`C, D ⊆ (ℕ → K) × (ℕ → ℕ)` are closed, `φ : C → (ℕ → K) × X` is continuous and
parameter-preserving, `ψ : D → (ℕ → K) × (X × X)` is continuous, `a` is an approximation, and
`B ⊆ (ℕ → K) × X` is quasi-Borel, then `terminalSet φ ψ a B` has uniformly analytic sections. -/
theorem terminalSet_hasUniformlyAnalyticSections
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C D : Set ((ℕ → K) × (ℕ → ℕ))} (hC : IsClosed C) (hD : IsClosed D)
    {φ : C → (ℕ → K) × X} (hφ_cont : Continuous φ) (hφ_pp : IsParameterPreserving φ)
    {ψ : D → (ℕ → K) × (X × X)} (hψ_cont : Continuous ψ)
    (a : Approximation) {B : Set ((ℕ → K) × X)} (hB : Descriptive.IsQuasiBorel B) :
    HasUniformlyAnalyticSections (terminalSet φ ψ a B) := by
  classical
  let _ : Encodable (ConfigCodeIndex a.n) := Encodable.ofCountable (ConfigCodeIndex a.n)
  let φOf : (ℕ → ℕ) → {u : List Bool // u.length = a.n} → (ℕ → ℕ) :=
    fun α u ↦ decodeConfigSeq a.n α (Sum.inl u)
  let ψOf :
      (ℕ → ℕ) → ∀ k : Fin a.n, {v : List Bool // v.length = a.n - (k.1 + 1)} → (ℕ → ℕ) :=
    fun α k v ↦ decodeConfigSeq a.n α (Sum.inr ⟨k, v⟩)
  have hφOf_cont :
      ∀ u : {u : List Bool // u.length = a.n}, Continuous (fun α ↦ φOf α u) := fun u ↦
    (continuous_apply (Sum.inl u : ConfigCodeIndex a.n)).comp (continuous_decodeConfigSeq a.n)
  have hψOf_cont :
      ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
        Continuous (fun α ↦ ψOf α k v) := fun k v ↦
    (continuous_apply (Sum.inr ⟨k, v⟩ : ConfigCodeIndex a.n)).comp
      (continuous_decodeConfigSeq a.n)
  let F₀ : Set ((ℕ → K) × (ℕ → ℕ)) :=
    {p : (ℕ → K) × (ℕ → ℕ) |
      encodeConfigSeq a.n (decodeConfigSeq a.n p.2) = p.2 ∧
      (∀ u, (p.1, φOf p.2 u) ∈ C) ∧
      (∀ k v, (p.1, ψOf p.2 k v) ∈ D) ∧
      (∀ u, φOf p.2 u ∈ PiNat.wordCylinder (a.φ u).1) ∧
      (∀ k v, ψOf p.2 k v ∈ PiNat.wordCylinder (a.ψ k v).1)}
  have hF₀ : IsClosed F₀ := by
    have h0 : IsClosed {p : (ℕ → K) × (ℕ → ℕ) |
        encodeConfigSeq a.n (decodeConfigSeq a.n p.2) = p.2} :=
      isClosed_eq
        ((continuous_encodeConfigSeq a.n).comp
          ((continuous_decodeConfigSeq a.n).comp continuous_snd))
        continuous_snd
    have h1 : IsClosed {p : (ℕ → K) × (ℕ → ℕ) | ∀ u, (p.1, φOf p.2 u) ∈ C} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦
        hC.preimage (continuous_fst.prodMk ((hφOf_cont u).comp continuous_snd))
    have h2 : IsClosed {p : (ℕ → K) × (ℕ → ℕ) | ∀ k v, (p.1, ψOf p.2 k v) ∈ D} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun v ↦
        hD.preimage (continuous_fst.prodMk ((hψOf_cont k v).comp continuous_snd))
    have h3 : IsClosed {p : (ℕ → K) × (ℕ → ℕ) |
        ∀ u, φOf p.2 u ∈ PiNat.wordCylinder (a.φ u).1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun u ↦
        (PiNat.isClosed_wordCylinder (a.φ u).1).preimage
          ((hφOf_cont u).comp continuous_snd)
    have h4 : IsClosed {p : (ℕ → K) × (ℕ → ℕ) |
        ∀ k v, ψOf p.2 k v ∈ PiNat.wordCylinder (a.ψ k v).1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun k ↦ isClosed_iInter fun v ↦
        (PiNat.isClosed_wordCylinder (a.ψ k v).1).preimage
          ((hψOf_cont k v).comp continuous_snd)
    exact h0.inter (h1.inter (h2.inter (h3.inter h4)))
  let lhs :
      ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}), F₀ → X × X :=
    fun k v p ↦ (ψ ⟨(p.1.1, ψOf p.1.2 k v), p.2.2.2.1 k v⟩).2
  let rhs :
      ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}), F₀ → X × X :=
    fun k v p ↦
      ((φ ⟨(p.1.1, φOf p.1.2 (canonicalWordBranch a.n k false v)), p.2.2.1 _⟩).2,
       (φ ⟨(p.1.1, φOf p.1.2 (canonicalWordBranch a.n k true v)), p.2.2.1 _⟩).2)
  have hlhs_cont :
      ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
        Continuous (lhs k v) := fun k v ↦
    continuous_snd.comp
      (hψ_cont.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          ((hψOf_cont k v).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
  have hbranch_cont :
      ∀ u : {u : List Bool // u.length = a.n},
        Continuous (fun p : F₀ ↦ (φ ⟨(p.1.1, φOf p.1.2 u), p.2.2.1 u⟩).2) := fun u ↦
    continuous_snd.comp
      (hφ_cont.comp
        (((continuous_fst.comp continuous_subtype_val).prodMk
          ((hφOf_cont u).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _))
  have hrhs_cont :
      ∀ (k : Fin a.n) (v : {v : List Bool // v.length = a.n - (k.1 + 1)}),
        Continuous (rhs k v) := fun k v ↦
    (hbranch_cont (canonicalWordBranch a.n k false v)).prodMk
      (hbranch_cont (canonicalWordBranch a.n k true v))
  let E : Set F₀ := ⋂ k, ⋂ v, {p : F₀ | lhs k v p = rhs k v p}
  have hE : IsClosed E :=
    isClosed_iInter fun k ↦ isClosed_iInter fun v ↦
      isClosed_eq (hlhs_cont k v) (hrhs_cont k v)
  let F : Set ((ℕ → K) × (ℕ → ℕ)) := Subtype.val '' E
  have hF : IsClosed F := hF₀.isClosedEmbedding_subtypeVal.isClosedMap E hE
  have hF_mem : ∀ p : F, p.1 ∈ F₀ ∧ ∀ k v, lhs k v ⟨p.1, p.2.choose_spec.2 ▸ p.2.choose.2⟩ =
      rhs k v ⟨p.1, p.2.choose_spec.2 ▸ p.2.choose.2⟩ := by
    intro p
    have hpF₀ : p.1 ∈ F₀ := p.2.choose_spec.2 ▸ p.2.choose.2
    refine ⟨hpF₀, fun k v ↦ ?_⟩
    have hpE : p.2.choose ∈ E := p.2.choose_spec.1
    have hsub : p.2.choose = ⟨p.1, hpF₀⟩ := Subtype.ext p.2.choose_spec.2
    have hkv := Set.mem_iInter.mp (Set.mem_iInter.mp hpE k) v
    rw [hsub] at hkv
    exact hkv
  let evalU : {u : List Bool // u.length = a.n} → F → (ℕ → K) × X :=
    fun u p ↦ φ ⟨(p.1.1, φOf p.1.2 u), (hF_mem p).1.2.1 u⟩
  have hevalU_cont : ∀ u, Continuous (evalU u) := fun u ↦
    hφ_cont.comp
      (((continuous_fst.comp continuous_subtype_val).prodMk
        ((hφOf_cont u).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  have _ : Countable {u : List Bool // u.length = a.n} :=
    Countable.of_equiv _ (listLengthEquivFinFun Bool a.n).symm
  let Qsub : Set F := ⋂ u, evalU u ⁻¹' B
  have hQsub : Descriptive.IsQuasiBorel Qsub :=
    Descriptive.IsQuasiBorel.iInter fun u ↦ hB.preimage (hevalU_cont u)
  have hQ_ua : HasUniformlyAnalyticSections (Subtype.val '' Qsub) :=
    (hasUniformlyAnalyticSections_of_isClosed_piNat hF).of_isQuasiBorel_subtype hQsub
  let Q : Set ((ℕ → K) × (ℕ → ℕ)) := Subtype.val '' Qsub
  have hQ_memF : ∀ p : Q, p.1 ∈ F := fun p ↦ Subtype.coe_image_subset F Qsub p.2
  let uCanon : {u : List Bool // u.length = a.n} :=
    ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩
  let proj : Q → (ℕ → K) × X :=
    fun p ↦ φ ⟨(p.1.1, φOf p.1.2 uCanon), (hF_mem ⟨p.1, hQ_memF p⟩).1.2.1 uCanon⟩
  have hproj_cont : Continuous proj :=
    hφ_cont.comp
      (((continuous_fst.comp continuous_subtype_val).prodMk
        ((hφOf_cont uCanon).comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _)
  have hproj_pp : IsParameterPreserving proj := fun p ↦ hφ_pp _
  have hRange : Set.range proj = terminalSet φ ψ a B := by
    ext ⟨σ, x⟩
    simp only [Set.mem_range, mem_terminalSet_iff]
    constructor
    · rintro ⟨p, hp⟩
      have hpF : p.1 ∈ F := hQ_memF p
      have hpQsub : (⟨p.1, hpF⟩ : F) ∈ Qsub := by
        obtain ⟨q, hqQsub, hqp⟩ := p.2
        have hsub : q = ⟨p.1, hpF⟩ := Subtype.ext hqp
        rwa [← hsub]
      have hpσ : p.1.1 = σ := by
        have h1 := congrArg Prod.fst hp
        rwa [hproj_pp p] at h1
      let γ : SigmaConfig C D φ ψ a.n σ :=
        { φMap := fun u ↦ φOf p.1.2 u
          ψMap := fun k v ↦ ψOf p.1.2 k v
          mem_C := fun u ↦ hpσ ▸ (hF_mem ⟨p.1, hpF⟩).1.2.1 u
          mem_D := fun k v ↦ hpσ ▸ (hF_mem ⟨p.1, hpF⟩).1.2.2.1 k v
          edge_eq := fun k v ↦ by
            have hkv := (hF_mem ⟨p.1, hpF⟩).2 k v
            dsimp only [lhs, rhs] at hkv
            subst hpσ
            exact hkv }
      refine ⟨γ, ⟨rfl, (hF_mem ⟨p.1, hpF⟩).1.2.2.2⟩, fun u ↦ ?_, ?_⟩
      · have huB : evalU u ⟨p.1, hpF⟩ ∈ B := Set.mem_iInter.mp hpQsub u
        have hfst : (evalU u ⟨p.1, hpF⟩).1 = σ := by
          rw [hφ_pp _, hpσ]
        have heq_pair : (σ, (evalU u ⟨p.1, hpF⟩).2) = evalU u ⟨p.1, hpF⟩ :=
          Prod.ext hfst.symm rfl
        have hsub : (⟨(σ, φOf p.1.2 u), γ.mem_C u⟩ : C) =
            ⟨(p.1.1, φOf p.1.2 u), (hF_mem ⟨p.1, hpF⟩).1.2.1 u⟩ :=
          Subtype.ext (Prod.ext hpσ.symm rfl)
        change (σ, (φ ⟨(σ, φOf p.1.2 u), γ.mem_C u⟩).2) ∈ B
        rw [hsub]
        exact heq_pair ▸ huB
      · have hsub : (⟨(σ, γ.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
            γ.mem_C _⟩ : C) =
            ⟨(p.1.1, φOf p.1.2 uCanon), (hF_mem ⟨p.1, hpF⟩).1.2.1 uCanon⟩ :=
          Subtype.ext (Prod.ext hpσ.symm rfl)
        rw [hsub]
        exact congrArg Prod.snd hp
    · rintro ⟨γ, hγa, hγB, hγval⟩
      obtain ⟨hγφ, hγψ⟩ := SigmaConfig.compatibleWithApprox_self_iff.mp hγa
      let f : ConfigCodeIndex a.n → (ℕ → ℕ) := fun i ↦
        match i with
        | Sum.inl u => γ.φMap u
        | Sum.inr ⟨k, v⟩ => γ.ψMap k v
      let α : ℕ → ℕ := encodeConfigSeq a.n f
      have hφOf_eq : ∀ u, φOf α u = γ.φMap u := fun u ↦ by
        simp [φOf, α, decodeConfigSeq_encodeConfigSeq, f]
      have hψOf_eq : ∀ k v, ψOf α k v = γ.ψMap k v := fun k v ↦ by
        simp [ψOf, α, decodeConfigSeq_encodeConfigSeq, f]
      have hpF₀ : (σ, α) ∈ F₀ := by
        refine ⟨by simp [α, decodeConfigSeq_encodeConfigSeq], fun u ↦ ?_, fun k v ↦ ?_,
          fun u ↦ ?_, fun k v ↦ ?_⟩
        · rw [hφOf_eq u]; exact γ.mem_C u
        · rw [hψOf_eq k v]; exact γ.mem_D k v
        · rw [hφOf_eq u]; exact hγφ u
        · rw [hψOf_eq k v]; exact hγψ k v
      have hpE : (⟨(σ, α), hpF₀⟩ : F₀) ∈ E := by
        refine Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mpr fun v ↦ ?_
        change lhs k v ⟨(σ, α), hpF₀⟩ = rhs k v ⟨(σ, α), hpF₀⟩
        dsimp only [lhs, rhs]
        have hDsub : (⟨(σ, ψOf α k v), hpF₀.2.2.1 k v⟩ : D) = ⟨(σ, γ.ψMap k v), γ.mem_D k v⟩ :=
          Subtype.ext (Prod.ext rfl (hψOf_eq k v))
        have hCsub : ∀ u, (⟨(σ, φOf α u), hpF₀.2.1 u⟩ : C) = ⟨(σ, γ.φMap u), γ.mem_C u⟩ :=
          fun u ↦ Subtype.ext (Prod.ext rfl (hφOf_eq u))
        rw [hDsub, hCsub, hCsub]
        exact γ.edge_eq k v
      have hpF : (σ, α) ∈ F := ⟨⟨(σ, α), hpF₀⟩, hpE, rfl⟩
      have hpQsub : (⟨(σ, α), hpF⟩ : F) ∈ Qsub := by
        refine Set.mem_iInter.mpr fun u ↦ ?_
        change evalU u ⟨(σ, α), hpF⟩ ∈ B
        dsimp only [evalU]
        have hCsub : (⟨(σ, φOf α u), (hF_mem ⟨(σ, α), hpF⟩).1.2.1 u⟩ : C) =
            ⟨(σ, γ.φMap u), γ.mem_C u⟩ :=
          Subtype.ext (Prod.ext rfl (hφOf_eq u))
        rw [hCsub]
        have hfst : (φ ⟨(σ, γ.φMap u), γ.mem_C u⟩).1 = σ := hφ_pp _
        have heq_pair : φ ⟨(σ, γ.φMap u), γ.mem_C u⟩ =
            (σ, (φ ⟨(σ, γ.φMap u), γ.mem_C u⟩).2) :=
          Prod.ext hfst rfl
        rw [heq_pair]
        exact hγB u
      have hpQ : (σ, α) ∈ Q := ⟨⟨(σ, α), hpF⟩, hpQsub, rfl⟩
      refine ⟨⟨(σ, α), hpQ⟩, ?_⟩
      dsimp only [proj]
      have hCsub : (⟨(σ, φOf α uCanon), (hF_mem ⟨(σ, α), hQ_memF ⟨(σ, α), hpQ⟩⟩).1.2.1 uCanon⟩ :
          C) =
          ⟨(σ, γ.φMap ⟨TauCeti.canonicalWord a.n, TauCeti.length_canonicalWord a.n⟩),
            γ.mem_C _⟩ :=
        Subtype.ext (Prod.ext rfl (hφOf_eq uCanon))
      rw [hCsub]
      exact Prod.ext (hφ_pp _) hγval
  rw [← hRange]
  exact hQ_ua.image_subtype hproj_cont hproj_pp

/-- **Uniformly analytic sections of localized terminal sets**: under the same hypotheses,
`localTerminalSet φ ψ s a B` has uniformly analytic sections for every `s : List K`. -/
theorem localTerminalSet_hasUniformlyAnalyticSections
    {K X : Type*} [TopologicalSpace K] [DiscreteTopology K]
    [TopologicalSpace X] [T2Space X]
    {C D : Set ((ℕ → K) × (ℕ → ℕ))} (hC : IsClosed C) (hD : IsClosed D)
    {φ : C → (ℕ → K) × X} (hφ_cont : Continuous φ) (hφ_pp : IsParameterPreserving φ)
    {ψ : D → (ℕ → K) × (X × X)} (hψ_cont : Continuous ψ)
    (s : List K) (a : Approximation) {B : Set ((ℕ → K) × X)} (hB : Descriptive.IsQuasiBorel B) :
    HasUniformlyAnalyticSections (localTerminalSet φ ψ s a B) :=
  (terminalSet_hasUniformlyAnalyticSections hC hD hφ_cont hφ_pp hψ_cont a
    hB).inter_isClosed_prod_univ (PiNat.isClosed_wordCylinder s)

end TerminalUniformAnalytic

/-! ### Fusion Limit Construction for Lemma 3.4 -/

section FusionLimit

private lemma reverse_res_prefix_of_le (c : ℕ → Bool) {m n : ℕ} (hmn : m ≤ n) :
    (PiNat.res c m).reverse <+: (PiNat.res c n).reverse := by
  rw [PiNat.reverse_res c m, PiNat.reverse_res c n, List.prefix_iff_eq_take]
  refine List.ext_getElem (by simp [hmn]) fun i hi₁ _ ↦ ?_
  simp only [List.length_ofFn] at hi₁
  simp

private lemma approxChain_n_mono {a : ℕ → Approximation}
    (ha_ext : ∀ n, IsOneStepExtension (a n) (a (n + 1)))
    {m n : ℕ} (hmn : m ≤ n) : (a m).n ≤ (a n).n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [(ha_ext n).n_eq]; exact Nat.le_succ_of_le ih

private lemma approxChain_φ_prefix {a : ℕ → Approximation}
    (ha_ext : ∀ n, IsOneStepExtension (a n) (a (n + 1)))
    {m n : ℕ} (hmn : m ≤ n)
    (u : {u : List Bool // u.length = (a m).n})
    (v : {v : List Bool // v.length = (a n).n})
    (huv : u.1 <+: v.1) :
    ((a m).φ u).1 <+: ((a n).φ v).1 := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have heq : u = v := Subtype.ext (huv.eq_of_length_le (by rw [u.2, v.2]))
    subst heq
    exact List.prefix_refl _
  | succ n hmn ih =>
    have hlen_le : (a n).n ≤ v.1.length := by
      rw [v.2, (ha_ext n).n_eq]
      exact Nat.le_succ _
    let w : {w : List Bool // w.length = (a n).n} :=
      ⟨v.1.take (a n).n, List.length_take_of_le hlen_le⟩
    have huw : u.1 <+: w.1 := by
      rw [List.prefix_iff_eq_take]
      have hlen_uw : u.1.length ≤ (a n).n := by
        rw [u.2]
        exact approxChain_n_mono ha_ext hmn
      conv_lhs => rw [List.prefix_iff_eq_take.mp huv]
      change v.1.take u.1.length = (v.1.take (a n).n).take u.1.length
      rw [List.take_take, Nat.min_eq_left hlen_uw]
    have hwv : w.1 <+: v.1 := List.take_prefix (a n).n v.1
    exact (ih w huw).trans ((ha_ext n).φ_prefix hwv)

private lemma approxChain_ψ_prefix {a : ℕ → Approximation}
    (ha_ext : ∀ n, IsOneStepExtension (a n) (a (n + 1)))
    {k m n : ℕ} (hk : k < (a m).n) (hmn : m ≤ n) (hkn : k < (a n).n)
    (u : {u : List Bool // u.length = (a m).n - (k + 1)})
    (v : {v : List Bool // v.length = (a n).n - (k + 1)})
    (huv : u.1 <+: v.1) :
    ((a m).ψ ⟨k, hk⟩ u).1 <+: ((a n).ψ ⟨k, hkn⟩ v).1 := by
  induction n, hmn using Nat.le_induction with
  | base =>
    have heq : u = v := Subtype.ext (huv.eq_of_length_le (by rw [u.2, v.2]))
    subst heq
    exact List.prefix_refl _
  | succ n hmn ih =>
    have hkn' : k < (a n).n := lt_of_lt_of_le hk (approxChain_n_mono ha_ext hmn)
    have hsub_le : (a n).n - (k + 1) ≤ (a (n + 1)).n - (k + 1) := by
      rw [(ha_ext n).n_eq]
      omega
    let w : {w : List Bool // w.length = (a n).n - (k + 1)} :=
      ⟨v.1.take ((a n).n - (k + 1)), List.length_take_of_le (hsub_le.trans_eq v.2.symm)⟩
    have huw : u.1 <+: w.1 := by
      rw [List.prefix_iff_eq_take]
      have hlen_uw : u.1.length ≤ (a n).n - (k + 1) := by
        rw [u.2]
        exact Nat.sub_le_sub_right (approxChain_n_mono ha_ext hmn) (k + 1)
      conv_lhs => rw [List.prefix_iff_eq_take.mp huv]
      change v.1.take u.1.length = (v.1.take ((a n).n - (k + 1))).take u.1.length
      rw [List.take_take, Nat.min_eq_left hlen_uw]
    have hwv : w.1 <+: v.1 := List.take_prefix ((a n).n - (k + 1)) v.1
    exact (ih hkn' w huw).trans ((ha_ext n).ψ_prefix ⟨k, hkn'⟩ hwv)

private lemma res_prependWord_canonicalWord_append (k : ℕ) (bit : Bool) (c : ℕ → Bool)
    {n : ℕ} (hkn : k ≤ n) :
    (PiNat.res (PiNat.prependWord (TauCeti.canonicalWord k ++ [bit]) c) (n + 1)).reverse =
      TauCeti.canonicalWord k ++ [bit] ++ (PiNat.res c (n - k)).reverse := by
  have hlen : (TauCeti.canonicalWord k ++ [bit]).length = k + 1 := by
    simp [TauCeti.length_canonicalWord]
  have hn_eq : n + 1 = (TauCeti.canonicalWord k ++ [bit]).length + (n - k) := by
    rw [hlen]
    omega
  rw [hn_eq, PiNat.res_prependWord_length_add, List.reverse_append, List.reverse_reverse]

/-- **Fusion limit construction**: given a fusion chain of approximations `a n` with `(a n).n = n`
and one-step extensions `a n ↦ a (n + 1)`, increasing words `s n` of length `n`, sequences
`σSeq n ∈ PiNat.wordCylinder (s n)`, and `σSeq n`-configurations `γ n` compatible with
`a (n + 1)`, there exist `σ : ℕ → K` and a continuous digraph homomorphism
`π : (ℕ → Bool) → X` from `gZero` to `{p : X × X | (σ, p) ∈ G}` (where `G = Set.range ψ`). -/
theorem exists_continuous_hom_gZero_of_fusionChain
    {K X : Type*} [TopologicalSpace K] [TopologicalSpace X] [T2Space X]
    {C D : Set ((ℕ → K) × (ℕ → ℕ))} (hC : IsClosed C) (hD : IsClosed D)
    {φ : C → (ℕ → K) × X} (hφ_cont : Continuous φ)
    {ψ : D → (ℕ → K) × (X × X)} (hψ_cont : Continuous ψ) (hψ_pp : IsParameterPreserving ψ)
    {G : Set ((ℕ → K) × (X × X))} (hG : Set.range ψ = G)
    (a : ℕ → Approximation) (s : ℕ → List K) (σSeq : ℕ → (ℕ → K))
    (γ : ∀ n, SigmaConfig C D φ ψ (a (n + 1)).n (σSeq n))
    (ha_n : ∀ n, (a n).n = n)
    (ha_ext : ∀ n, IsOneStepExtension (a n) (a (n + 1)))
    (hs_len : ∀ n, (s n).length = n)
    (hs_pref : ∀ n, s n <+: s (n + 1))
    (hσSeq : ∀ n, σSeq n ∈ PiNat.wordCylinder (s n))
    (hγ : ∀ n, (γ n).CompatibleWithApprox (a (n + 1))) :
    ∃ (σ : ℕ → K) (π : (ℕ → Bool) → X),
      Continuous π ∧ IsDigraphHom gZero {p : X × X | (σ, p) ∈ G} π := by
  classical
  have hlen_tendsto : Filter.Tendsto (fun n ↦ (s n).length) .atTop .atTop := by
    have hfun : (fun n ↦ (s n).length) = id := funext hs_len
    rw [hfun]
    exact tendsto_id
  obtain ⟨σ, hσ_lim⟩ :=
    PiNat.exists_tendsto_of_mem_wordCylinder hs_pref hlen_tendsto hσSeq
  let resA : ∀ (c : ℕ → Bool) (n : ℕ), {u : List Bool // u.length = (a n).n} :=
    fun c n ↦ ⟨(PiNat.res c n).reverse, by simp [ha_n n]⟩
  have hresA_pref : ∀ (c : ℕ → Bool) {m n : ℕ}, m ≤ n → (resA c m).1 <+: (resA c n).1 :=
    fun c _ _ hmn ↦ reverse_res_prefix_of_le c hmn
  let φ' : (ℕ → Bool) → (ℕ → ℕ) := fun c j ↦
    ((a (j + 1)).φ (resA c (j + 1))).1[j]'(by
      rw [((a (j + 1)).φ (resA c (j + 1))).2, ha_n (j + 1)]
      exact Nat.lt_succ_self j)
  have hφ'_mem_cyl :
      ∀ (c : ℕ → Bool) (n : ℕ), φ' c ∈ PiNat.wordCylinder ((a n).φ (resA c n)).1 := by
    intro c n
    rw [PiNat.mem_wordCylinder_iff]
    intro j hj
    rw [((a n).φ (resA c n)).2, ha_n n] at hj
    have hpref := approxChain_φ_prefix ha_ext (Nat.succ_le_of_lt hj)
      (resA c (j + 1)) (resA c n) (hresA_pref c (Nat.succ_le_of_lt hj))
    exact hpref.getElem _
  have hφ'_cont : Continuous φ' := by
    refine continuous_pi fun j ↦ continuous_iff_continuousAt.mpr fun c ↦
      tendsto_const_nhds.congr' ?_
    filter_upwards [(PiNat.isOpen_cylinder (fun _ ↦ Bool) c (j + 1)).mem_nhds
      (PiNat.self_mem_cylinder c (j + 1))] with c' hc'
    have hres_eq : resA c' (j + 1) = resA c (j + 1) := by
      ext1
      dsimp only [resA]
      rw [PiNat.res_eq_res.mpr (PiNat.mem_cylinder_iff.mp hc')]
    dsimp only [φ']
    simp_rw [hres_eq]
  have hφ'_tendsto :
      ∀ c : ℕ → Bool,
        Filter.Tendsto (fun n ↦ (γ n).φMap (resA c (n + 1))) .atTop (𝓝 (φ' c)) := by
    intro c
    rw [tendsto_pi_nhds]
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop j] with n (hn : j ≤ n)
    have hj_len : j < ((a (n + 1)).φ (resA c (n + 1))).1.length := by
      rw [((a (n + 1)).φ (resA c (n + 1))).2, ha_n (n + 1)]
      omega
    have h1 : (γ n).φMap (resA c (n + 1)) j =
        ((a (n + 1)).φ (resA c (n + 1))).1[j]'hj_len :=
      PiNat.mem_wordCylinder_iff.mp
        ((SigmaConfig.compatibleWithApprox_self_iff.mp (hγ n)).1 (resA c (n + 1))) j hj_len
    have h2 : φ' c j = ((a (n + 1)).φ (resA c (n + 1))).1[j]'hj_len :=
      PiNat.mem_wordCylinder_iff.mp (hφ'_mem_cyl c (n + 1)) j hj_len
    exact h2.trans h1.symm
  have hmem_C : ∀ c : ℕ → Bool, (σ, φ' c) ∈ C := fun c ↦
    hC.mem_of_tendsto (hσ_lim.prodMk_nhds (hφ'_tendsto c))
      (Filter.Eventually.of_forall fun n ↦ (γ n).mem_C (resA c (n + 1)))
  let resSub :
      ∀ (c : ℕ → Bool) (n k : ℕ), k < n →
        {v : List Bool // v.length = (a n).n - (k + 1)} :=
    fun c n k _ ↦ ⟨(PiNat.res c (n - (k + 1))).reverse, by simp [ha_n n]⟩
  let ψ' : ℕ → (ℕ → Bool) → (ℕ → ℕ) := fun k c j ↦
    ((a (max k j + 1)).ψ ⟨k, by rw [ha_n (max k j + 1)]; omega⟩
      (resSub c (max k j + 1) k (by omega))).1[j]'(by
      rw [((a (max k j + 1)).ψ _ _).2, ha_n (max k j + 1)]
      omega)
  have hψ'_mem_cyl :
      ∀ (k : ℕ) (c : ℕ → Bool) (n : ℕ) (hkn : k < n),
        ψ' k c ∈ PiNat.wordCylinder
          ((a n).ψ ⟨k, by rw [ha_n n]; exact hkn⟩ (resSub c n k hkn)).1 := by
    intro k c n hkn
    rw [PiNat.mem_wordCylinder_iff]
    intro j hj
    rw [((a n).ψ _ _).2, ha_n n] at hj
    have hm_le : max k j + 1 ≤ n := by omega
    have hpref := approxChain_ψ_prefix ha_ext
      (by rw [ha_n (max k j + 1)]; omega) hm_le (by rw [ha_n n]; exact hkn)
      (resSub c (max k j + 1) k (by omega)) (resSub c n k hkn)
      (reverse_res_prefix_of_le c (by omega))
    exact hpref.getElem _
  let ψSeq : ℕ → (ℕ → Bool) → ℕ → (ℕ → ℕ) := fun k c n ↦
    if h : k ≤ n then
      (γ n).ψMap ⟨k, by rw [ha_n (n + 1)]; omega⟩ (resSub c (n + 1) k (by omega))
    else fun _ ↦ 0
  have hψ'_tendsto :
      ∀ (k : ℕ) (c : ℕ → Bool),
        Filter.Tendsto (ψSeq k c) .atTop (𝓝 (ψ' k c)) := by
    intro k c
    rw [tendsto_pi_nhds]
    intro j
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (max k j)] with n (hn : max k j ≤ n)
    have hkn : k ≤ n := (le_max_left k j).trans hn
    have hj_len : j < ((a (n + 1)).ψ ⟨k, by rw [ha_n (n + 1)]; omega⟩
        (resSub c (n + 1) k (by omega))).1.length := by
      rw [((a (n + 1)).ψ _ _).2, ha_n (n + 1)]
      have : j ≤ n := (le_max_right k j).trans hn
      omega
    have h1 : ψSeq k c n j =
        ((a (n + 1)).ψ ⟨k, by rw [ha_n (n + 1)]; omega⟩
          (resSub c (n + 1) k (by omega))).1[j]'hj_len := by
      dsimp only [ψSeq]
      rw [dite_eq_left hkn]
      exact PiNat.mem_wordCylinder_iff.mp
        ((SigmaConfig.compatibleWithApprox_self_iff.mp (hγ n)).2
          ⟨k, by rw [ha_n (n + 1)]; omega⟩ (resSub c (n + 1) k (by omega))) j hj_len
    have h2 : ψ' k c j =
        ((a (n + 1)).ψ ⟨k, by rw [ha_n (n + 1)]; omega⟩
          (resSub c (n + 1) k (by omega))).1[j]'hj_len :=
      PiNat.mem_wordCylinder_iff.mp (hψ'_mem_cyl k c (n + 1) (by omega)) j hj_len
    exact h2.trans h1.symm
  have hmem_D : ∀ (k : ℕ) (c : ℕ → Bool), (σ, ψ' k c) ∈ D := by
    intro k c
    refine hD.mem_of_tendsto (hσ_lim.prodMk_nhds (hψ'_tendsto k c)) ?_
    filter_upwards [Filter.Ici_mem_atTop k] with n (hkn : k ≤ n)
    dsimp only [ψSeq]
    rw [dite_eq_left hkn]
    exact (γ n).mem_D ⟨k, by rw [ha_n (n + 1)]; omega⟩ (resSub c (n + 1) k (by omega))
  let π : (ℕ → Bool) → X := fun c ↦ (φ ⟨(σ, φ' c), hmem_C c⟩).2
  refine ⟨σ, π, ?_, ?_⟩
  · exact continuous_snd.comp
      (hφ_cont.comp ((continuous_const.prodMk hφ'_cont).subtype_mk _))
  · rw [isDigraphHom_iff]
    intro c₀ c₁ hc₀₁
    obtain ⟨k, c, rfl, rfl⟩ := mem_gZero_iff.mp hc₀₁
    let wF := TauCeti.canonicalWord k ++ [false]
    let wT := TauCeti.canonicalWord k ++ [true]
    have hD_ev : ∀ᶠ n in Filter.atTop, (σSeq n, ψSeq k c n) ∈ D := by
      filter_upwards [Filter.Ici_mem_atTop k] with n (hkn : k ≤ n)
      dsimp only [ψSeq]
      rw [dite_eq_left hkn]
      exact (γ n).mem_D ⟨k, by rw [ha_n (n + 1)]; omega⟩ (resSub c (n + 1) k (by omega))
    let qSeq : ℕ → D := fun n ↦
      if h : (σSeq n, ψSeq k c n) ∈ D then ⟨(σSeq n, ψSeq k c n), h⟩
      else ⟨(σ, ψ' k c), hmem_D k c⟩
    have hq_lim : Filter.Tendsto qSeq .atTop (𝓝 ⟨(σ, ψ' k c), hmem_D k c⟩) := by
      rw [tendsto_subtype_rng]
      refine (hσ_lim.prodMk_nhds (hψ'_tendsto k c)).congr' ?_
      filter_upwards [hD_ev] with n hn
      dsimp only [Function.comp_apply, qSeq]
      rw [dite_eq_left hn]
    have hψ_lim :
        Filter.Tendsto (fun n ↦ (ψ (qSeq n)).2) .atTop
          (𝓝 (ψ ⟨(σ, ψ' k c), hmem_D k c⟩).2) :=
      (continuous_snd.comp hψ_cont).continuousAt.tendsto.comp hq_lim
    let pFSeq : ℕ → C := fun n ↦
      ⟨(σSeq n, (γ n).φMap (resA (PiNat.prependWord wF c) (n + 1))),
        (γ n).mem_C (resA (PiNat.prependWord wF c) (n + 1))⟩
    let pTSeq : ℕ → C := fun n ↦
      ⟨(σSeq n, (γ n).φMap (resA (PiNat.prependWord wT c) (n + 1))),
        (γ n).mem_C (resA (PiNat.prependWord wT c) (n + 1))⟩
    have hpF_lim :
        Filter.Tendsto pFSeq .atTop
          (𝓝 ⟨(σ, φ' (PiNat.prependWord wF c)), hmem_C (PiNat.prependWord wF c)⟩) := by
      rw [tendsto_subtype_rng]
      exact hσ_lim.prodMk_nhds (hφ'_tendsto (PiNat.prependWord wF c))
    have hpT_lim :
        Filter.Tendsto pTSeq .atTop
          (𝓝 ⟨(σ, φ' (PiNat.prependWord wT c)), hmem_C (PiNat.prependWord wT c)⟩) := by
      rw [tendsto_subtype_rng]
      exact hσ_lim.prodMk_nhds (hφ'_tendsto (PiNat.prependWord wT c))
    have hφ_lim :
        Filter.Tendsto (fun n ↦ ((φ (pFSeq n)).2, (φ (pTSeq n)).2)) .atTop
          (𝓝 (π (PiNat.prependWord wF c), π (PiNat.prependWord wT c))) :=
      ((continuous_snd.comp hφ_cont).continuousAt.tendsto.comp hpF_lim).prodMk_nhds
        ((continuous_snd.comp hφ_cont).continuousAt.tendsto.comp hpT_lim)
    have heq_ev :
        ∀ᶠ n in Filter.atTop, (ψ (qSeq n)).2 = ((φ (pFSeq n)).2, (φ (pTSeq n)).2) := by
      filter_upwards [Filter.Ici_mem_atTop k] with n (hkn : k ≤ n)
      have hmemDn : (σSeq n, ψSeq k c n) ∈ D := by
        dsimp only [ψSeq]
        rw [dite_eq_left hkn]
        exact (γ n).mem_D ⟨k, by rw [ha_n (n + 1)]; omega⟩ (resSub c (n + 1) k (by omega))
      have hq_eq : qSeq n =
          ⟨(σSeq n, (γ n).ψMap ⟨k, by rw [ha_n (n + 1)]; omega⟩
            (resSub c (n + 1) k (by omega))),
            (γ n).mem_D ⟨k, by rw [ha_n (n + 1)]; omega⟩ (resSub c (n + 1) k (by omega))⟩ := by
        refine Subtype.ext (Prod.ext ?_ ?_)
        · dsimp only [qSeq]
          rw [dite_eq_left hmemDn]
        · dsimp only [qSeq]
          rw [dite_eq_left hmemDn]
          exact dite_eq_left hkn
      rw [hq_eq]
      refine (γ n).edge_eq_of_eq ⟨k, by rw [ha_n (n + 1)]; omega⟩
        (resSub c (n + 1) k (by omega)) ?_ ?_
      · simpa [resA, resSub, wF] using res_prependWord_canonicalWord_append k false c hkn
      · simpa [resA, resSub, wT] using res_prependWord_canonicalWord_append k true c hkn
    have hsnd :
        (ψ ⟨(σ, ψ' k c), hmem_D k c⟩).2 =
          (π (PiNat.prependWord wF c), π (PiNat.prependWord wT c)) :=
      tendsto_nhds_unique (hψ_lim.congr' heq_ev) hφ_lim
    have hfst : (ψ ⟨(σ, ψ' k c), hmem_D k c⟩).1 = σ := hψ_pp _
    rw [← hG]
    exact ⟨⟨(σ, ψ' k c), hmem_D k c⟩, Prod.ext hfst hsnd⟩

end FusionLimit

end Papers.arxiv_2610_25587
