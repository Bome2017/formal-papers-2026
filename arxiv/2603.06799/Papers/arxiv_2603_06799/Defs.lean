module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Basu, Daniel Dobak, Vojtěch Rödl,
   Marcelo Sales, "On Ramsey numbers of Steiner systems", arXiv:2603.06799,
   https://arxiv.org/abs/2603.06799. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Degeneracy
public import PaperLib.Combinatorics.Hypergraph.LinearBerge
public import PaperLib.Combinatorics.Hypergraph.Uniform
public import PaperLib.Combinatorics.Ramsey.HypergraphRamsey
public import PaperLib.Combinatorics.Ramsey.ShiftGraph
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Partial Steiner Systems, Ramsey Numbers, and Ordered Hypergraph Families

This module formalizes the foundational definitions and basic properties from Sections 1, 2,
and 3 of Ayush Basu, Daniel Dobak, Vojtěch Rödl, and Marcelo Sales, *"On Ramsey numbers of
Steiner systems"* (`arXiv:2603.06799`):

- The real-valued base-2 tower function `towerReal` ($t_0(x) = x$, $t_{i+1}(x) = 2^{t_i(x)}$)
  and its bridge to `Finset.tower`.
- Partial Steiner $(k, \ell)$-systems (`IsPartialSteinerSystem`) on canonical
  `TauCeti.UniformHypergraph` carriers, with equivalences to codegree bounds, pairwise edge
  intersection bounds, and hypergraph linearity at $\ell = 2$.
- Hypergraph arrow relations (`Arrows`, $[N] \longrightarrow (H)_r^k$) and Ramsey numbers
  (`ramseyNumber`, $R(H; r)$), proved finite via `Finset.exists_isHypergraphRamsey`.
- Finite linearly ordered $k$-uniform hypergraphs (`OrderedHypergraph`), order reversal (`rev`),
  ordered hypergraph embeddings (`IsOrdEmbed`, `OrdEmbeds`), ordered Ramsey arrows (`ArrowsOrd`),
  and the universal ordering arrow relation (`OrdArrows`, $H \to_{\mathrm{ord}} \mathcal{F}$).
- The index family $\Omega_I = \{2, \ldots, n\}^{(k-1)} \cup \{I\}$ (`omegaSet`) and the ordered
  hypergraph families $\mathcal{F}_I^{(k)}(n)$ (`FFamily`), $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$
  (`revFFamily`), $\mathcal{F}_I^*(n, k)$ (`FStar`), $\mathcal{G}_I^{(k)}(n)$ (`GFamily`), and
  $\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$ (`revGFamily`), together with canonical inhabitants and the
  inclusions $\mathcal{G}_I^{(k)}(n) \subseteq \mathcal{F}_I^{(k)}(n)$ and
  $\mathrm{rev}\,\mathcal{G}_I^{(k)}(n) \subseteq \mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$.

## Main declarations

- `Papers.«arxiv-2603.06799».towerReal`: real-valued base-2 tower function $t_i(x)$.
- `Papers.«arxiv-2603.06799».IsPartialSteinerSystem`: partial Steiner $(k, \ell)$-system predicate.
- `Papers.«arxiv-2603.06799».Arrows`: hypergraph Ramsey arrow relation
  $[N] \longrightarrow (H)_r^k$.
- `Papers.«arxiv-2603.06799».ramseyNumber`: hypergraph Ramsey number $R(H; r)$.
- `Papers.«arxiv-2603.06799».OrderedHypergraph`: finite linearly ordered $k$-uniform hypergraphs.
- `Papers.«arxiv-2603.06799».ArrowsOrd`: ordered hypergraph arrow relation
  $[N] \longrightarrow (F, <)_r^k$.
- `Papers.«arxiv-2603.06799».OrdArrows`: universal vertex-ordering arrow relation
  $H \to_{\mathrm{ord}} \mathcal{F}$.
- `Papers.«arxiv-2603.06799».FFamily`, `revFFamily`, `FStar`: stepping-up families of ordered
  $k$-graphs.
- `Papers.«arxiv-2603.06799».GFamily`, `revGFamily`: strict ordered $(k, k-1)$-system subfamilies.

## Source correspondence

- `ramsey_steiner.tex`, lines 190–209 (`\label{eq:arrow}`): `towerReal`, `IsPartialSteinerSystem`,
  `Arrows`, `ramseyNumber`.
- `ramsey_steiner.tex`, lines 321–339 (`\label{def:F_I}`): `FFamily`, `revFFamily`, `FStar`.
- `ramsey_steiner.tex`, lines 3001–3024 (`\label{def:G_I}`): `OrdArrows`, `omegaSet`, `GFamily`,
  `revGFamily`, `GFamily_subset_FFamily`, `revGFamily_subset_revFFamily`.
-/

public section

namespace Papers.arxiv_2603_06799

open Finset TauCeti

universe u v w

/-! ### Real-valued tower function -/

/-- The base-2 tower function $t_i : \mathbb{R} \to \mathbb{R}$ defined recursively by
$t_0(x) = x$ and $t_{i+1}(x) = 2^{t_i(x)}$. -/
noncomputable def towerReal : ℕ → ℝ → ℝ
  | 0, x => x
  | i + 1, x => (2 : ℝ) ^ towerReal i x

@[simp]
lemma towerReal_zero (x : ℝ) : towerReal 0 x = x := by rfl

@[simp]
lemma towerReal_succ (i : ℕ) (x : ℝ) : towerReal (i + 1) x = (2 : ℝ) ^ towerReal i x := by rfl

lemma towerReal_pos {i : ℕ} {x : ℝ} (hx : 0 < x) : 0 < towerReal i x := by
  induction i with
  | zero => exact hx
  | succ j _ =>
    rw [towerReal_succ]
    positivity

lemma towerReal_nonneg {i : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ towerReal i x := by
  induction i with
  | zero => exact hx
  | succ j _ =>
    rw [towerReal_succ]
    positivity

lemma towerReal_succ_pos (i : ℕ) (x : ℝ) : 0 < towerReal (i + 1) x := by
  rw [towerReal_succ]
  positivity

/-- For every height $i$, `towerReal i` is strictly increasing on $\mathbb{R}$. -/
theorem towerReal_strictMono (i : ℕ) : StrictMono (towerReal i) := by
  induction i with
  | zero => exact fun _ _ h ↦ h
  | succ j ih =>
    intro x y hxy
    rw [towerReal_succ, towerReal_succ]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (ih hxy)

theorem towerReal_mono (i : ℕ) : Monotone (towerReal i) :=
  (towerReal_strictMono i).monotone

@[simp]
lemma towerReal_le_towerReal_iff {i : ℕ} {x y : ℝ} :
    towerReal i x ≤ towerReal i y ↔ x ≤ y :=
  (towerReal_strictMono i).le_iff_le

@[simp]
lemma towerReal_lt_towerReal_iff {i : ℕ} {x y : ℝ} :
    towerReal i x < towerReal i y ↔ x < y :=
  (towerReal_strictMono i).lt_iff_lt

/-- On natural-number inputs, `towerReal i m` agrees with `Finset.tower (i + 1) m`. -/
theorem towerReal_natCast (i m : ℕ) : towerReal i (m : ℝ) = (Finset.tower (i + 1) m : ℝ) := by
  induction i with
  | zero => simp [Finset.tower_one]
  | succ j ih =>
    rw [towerReal_succ, ih, Real.rpow_natCast, Finset.tower_succ_succ]
    norm_cast

/-! ### Partial Steiner $(k, \ell)$-systems -/

/-- A $k$-uniform hypergraph $H$ is a *partial Steiner $(k, \ell)$-system* (or $(k, \ell)$-system)
if every $\ell$-element subset of $V$ is contained in at most one edge of $H$. -/
def IsPartialSteinerSystem {k : ℕ} {V : Type*} (ℓ : ℕ) (H : UniformHypergraph k V) : Prop :=
  ∀ ⦃T : Finset V⦄, #T = ℓ →
    ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → T ⊆ e₁ →
    ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges → T ⊆ e₂ → e₁ = e₂

lemma isPartialSteinerSystem_def {k : ℕ} {V : Type*} (ℓ : ℕ) (H : UniformHypergraph k V) :
    IsPartialSteinerSystem ℓ H =
      (∀ ⦃T : Finset V⦄, #T = ℓ →
        ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → T ⊆ e₁ →
        ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges → T ⊆ e₂ → e₁ = e₂) := by rfl

lemma isPartialSteinerSystem_iff {k ℓ : ℕ} {V : Type*} {H : UniformHypergraph k V} :
    IsPartialSteinerSystem ℓ H ↔
      ∀ ⦃T : Finset V⦄, #T = ℓ →
        ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges → T ⊆ e₁ →
        ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges → T ⊆ e₂ → e₁ = e₂ := Iff.rfl

/-- Characterization of partial Steiner $(k, \ell)$-systems by $\ell$-set codegree at most $1$. -/
theorem isPartialSteinerSystem_iff_codegree_le_one {k ℓ : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} :
    IsPartialSteinerSystem ℓ H ↔ ∀ ⦃T : Finset V⦄, #T = ℓ → H.codegree T ≤ 1 := by
  rw [isPartialSteinerSystem_iff]
  constructor
  · intro h T hT
    rw [UniformHypergraph.codegree_def, Finset.card_le_one_iff]
    intro e₁ e₂ he₁ he₂
    rw [Finset.mem_filter] at he₁ he₂
    exact h hT he₁.1 he₁.2 he₂.1 he₂.2
  · intro h T hT e₁ he₁ hTe₁ e₂ he₂ hTe₂
    have hle := h hT
    rw [UniformHypergraph.codegree_def, Finset.card_le_one_iff] at hle
    exact hle (Finset.mem_filter.mpr ⟨he₁, hTe₁⟩) (Finset.mem_filter.mpr ⟨he₂, hTe₂⟩)

/-- Characterization of partial Steiner $(k, \ell)$-systems by pairwise edge intersections having
size strictly less than $\ell$. -/
theorem isPartialSteinerSystem_iff_card_inter_lt {k ℓ : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph k V} :
    IsPartialSteinerSystem ℓ H ↔
      ∀ ⦃e₁ : Finset V⦄, e₁ ∈ H.edges →
      ∀ ⦃e₂ : Finset V⦄, e₂ ∈ H.edges → e₁ ≠ e₂ → #(e₁ ∩ e₂) < ℓ := by
  rw [isPartialSteinerSystem_iff]
  constructor
  · intro h e₁ he₁ e₂ he₂ hne
    by_contra! hge
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hge
    exact hne (h hTcard he₁ (hTsub.trans Finset.inter_subset_left)
      he₂ (hTsub.trans Finset.inter_subset_right))
  · intro h T hT e₁ he₁ hTe₁ e₂ he₂ hTe₂
    by_contra hne
    have hlt := h he₁ he₂ hne
    have hle : ℓ ≤ #(e₁ ∩ e₂) := hT ▸ Finset.card_le_card (Finset.subset_inter hTe₁ hTe₂)
    omega

/-- A partial Steiner $(k, 2)$-system is equivalently a linear $k$-uniform hypergraph. -/
theorem isPartialSteinerSystem_two_iff_isLinear {k : ℕ} {V : Type*} {H : UniformHypergraph k V} :
    IsPartialSteinerSystem 2 H ↔ H.IsLinear := by
  classical
  rw [isPartialSteinerSystem_iff_card_inter_lt, UniformHypergraph.isLinear_iff_card_inter_le_one]
  constructor <;> intro h e₁ he₁ e₂ he₂ hne <;> specialize h he₁ he₂ hne <;> omega

@[simp]
theorem isPartialSteinerSystem_empty (k ℓ : ℕ) (V : Type*) :
    IsPartialSteinerSystem ℓ (UniformHypergraph.empty k V) := by
  intro _ _ _ he₁
  simp at he₁

theorem IsPartialSteinerSystem.of_edges_subset {k ℓ : ℕ} {V : Type*}
    {H₁ H₂ : UniformHypergraph k V} (h : IsPartialSteinerSystem ℓ H₂)
    (hsub : H₁.edges ⊆ H₂.edges) : IsPartialSteinerSystem ℓ H₁ :=
  fun _ hT _ he₁ hTe₁ _ he₂ hTe₂ ↦ h hT (hsub he₁) hTe₁ (hsub he₂) hTe₂

theorem IsPartialSteinerSystem.mapEmb {k ℓ : ℕ} {U V : Type*}
    {H : UniformHypergraph k U} (h : IsPartialSteinerSystem ℓ H) (f : U ↪ V) :
    IsPartialSteinerSystem ℓ (H.mapEmb f) := by
  classical
  rw [isPartialSteinerSystem_iff_card_inter_lt] at h ⊢
  intro e₁ he₁ e₂ he₂ hne
  rw [UniformHypergraph.mem_mapEmb_edges_iff] at he₁ he₂
  rcases he₁ with ⟨f₁, hf₁, rfl⟩
  rcases he₂ with ⟨f₂, hf₂, rfl⟩
  have hne' : f₁ ≠ f₂ := fun hEq ↦ hne (by rw [hEq])
  rw [← Finset.map_inter, Finset.card_map]
  exact h hf₁ hf₂ hne'

theorem IsPartialSteinerSystem.mapEquiv {k ℓ : ℕ} {U V : Type*}
    {H : UniformHypergraph k U} (h : IsPartialSteinerSystem ℓ H) (φ : U ≃ V) :
    IsPartialSteinerSystem ℓ (H.mapEquiv φ) := by
  rw [← UniformHypergraph.mapEmb_toEmbedding_eq_mapEquiv]
  exact h.mapEmb φ.toEmbedding

theorem IsPartialSteinerSystem.iso_iff {k ℓ : ℕ} {U V : Type*}
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    IsPartialSteinerSystem ℓ F ↔ IsPartialSteinerSystem ℓ H := by
  have hH : H = F.mapEquiv φ.toEquiv := by
    ext e
    rw [UniformHypergraph.mem_mapEquiv_edges_iff]
    have := (φ.symm.map_mem_edges_iff (e := e)).symm
    simpa [UniformHypergraph.Iso.symm_toEquiv] using this
  rw [hH]
  refine ⟨fun h ↦ h.mapEquiv φ.toEquiv, fun h ↦ ?_⟩
  have := h.mapEquiv φ.toEquiv.symm
  simpa [UniformHypergraph.mapEquiv_trans, UniformHypergraph.mapEquiv_id] using this

/-! ### Unordered hypergraph arrow relation and Ramsey numbers -/

/-- An injective map `f : V ↪ W` embeds `H` monochromatically in color `i` under `c` if every
edge of `H` maps to an edge of color `i`. -/
def IsMonoCopy {k : ℕ} {V W κ : Type*} (H : UniformHypergraph k V)
    (c : {e : Finset W // #e = k} → κ) (i : κ) (f : V ↪ W) : Prop :=
  ∀ (e : Finset V) (he : e ∈ H.edges),
    c ⟨e.map f, (Finset.card_map f).trans (H.edge_card e he)⟩ = i

@[simp]
lemma isMonoCopy_iff {k : ℕ} {V W κ : Type*} {H : UniformHypergraph k V}
    {c : {e : Finset W // #e = k} → κ} {i : κ} {f : V ↪ W} :
    IsMonoCopy H c i f ↔
      ∀ (e : Finset V) (he : e ∈ H.edges),
        c ⟨e.map f, (Finset.card_map f).trans (H.edge_card e he)⟩ = i := Iff.rfl

/-- A coloring `c` of the `k`-subsets of `W` contains a monochromatic copy of `H` in color `i`. -/
def ContainsMonoCopy {k : ℕ} {V W κ : Type*} (H : UniformHypergraph k V)
    (c : {e : Finset W // #e = k} → κ) (i : κ) : Prop :=
  ∃ f : V ↪ W, IsMonoCopy H c i f

@[simp]
lemma containsMonoCopy_iff {k : ℕ} {V W κ : Type*} {H : UniformHypergraph k V}
    {c : {e : Finset W // #e = k} → κ} {i : κ} :
    ContainsMonoCopy H c i ↔ ∃ f : V ↪ W, IsMonoCopy H c i f := Iff.rfl

/-- The hypergraph Ramsey arrow relation $[N] \longrightarrow (H)_r^k$: every $r$-coloring of the
$k$-element subsets of `Fin N` yields a monochromatic copy of `H`. -/
def Arrows {k : ℕ} {V : Type*} (N : ℕ) (H : UniformHypergraph k V) (r : ℕ) : Prop :=
  ∀ c : {e : Finset (Fin N) // #e = k} → Fin r, ∃ i : Fin r, ContainsMonoCopy H c i

lemma arrows_def {k : ℕ} {V : Type*} (N : ℕ) (H : UniformHypergraph k V) (r : ℕ) :
    Arrows N H r =
      (∀ c : {e : Finset (Fin N) // #e = k} → Fin r, ∃ i : Fin r, ContainsMonoCopy H c i) := by rfl

@[simp]
lemma arrows_iff {k N r : ℕ} {V : Type*} {H : UniformHypergraph k V} :
    Arrows N H r ↔
      ∀ c : {e : Finset (Fin N) // #e = k} → Fin r, ∃ i : Fin r, ContainsMonoCopy H c i :=
  Iff.rfl

/-- The Ramsey number $R(H; r)$ of a $k$-uniform hypergraph $H$ in $r$ colors: the minimum integer
$N$ such that $[N] \longrightarrow (H)_r^k$. -/
noncomputable def ramseyNumber {k : ℕ} {V : Type*} (H : UniformHypergraph k V) (r : ℕ) : ℕ :=
  sInf {N : ℕ | Arrows N H r}

lemma ramseyNumber_def {k : ℕ} {V : Type*} (H : UniformHypergraph k V) (r : ℕ) :
    ramseyNumber H r = sInf {N : ℕ | Arrows N H r} := by rfl

theorem Arrows.of_le {k N₁ N₂ r : ℕ} {V : Type*} {H : UniformHypergraph k V}
    (hN : N₁ ≤ N₂) (h : Arrows N₁ H r) : Arrows N₂ H r := by
  intro c
  let emb : Fin N₁ ↪ Fin N₂ := (Fin.castLEOrderEmb hN).toEmbedding
  let c' : {e : Finset (Fin N₁) // #e = k} → Fin r :=
    fun e ↦ c ⟨e.1.map emb, (Finset.card_map emb).trans e.2⟩
  obtain ⟨i, f, hf⟩ := h c'
  refine ⟨i, f.trans emb, fun e he ↦ ?_⟩
  have hfe := hf e he
  dsimp [c'] at hfe
  convert hfe using 2
  ext x
  simp

theorem Arrows.of_embeds {k N r : ℕ} {U V : Type*} [DecidableEq V]
    {F : UniformHypergraph k U} {H : UniformHypergraph k V}
    (hemb : F.Embeds H) (h : Arrows N H r) : Arrows N F r := by
  rcases UniformHypergraph.embeds_iff.mp hemb with ⟨g, hg⟩
  rcases UniformHypergraph.isEmbed_iff.mp hg with ⟨hgInj, hgHom⟩
  have hgEdges := UniformHypergraph.isHom_iff.mp hgHom
  let gEmb : U ↪ V := ⟨g, hgInj⟩
  intro c
  obtain ⟨i, f, hf⟩ := h c
  refine ⟨i, gEmb.trans f, fun e he ↦ ?_⟩
  have heg : e.image g ∈ H.edges := hgEdges e he
  have hmap : e.map gEmb = e.image g := Finset.map_eq_image gEmb e
  have hfe := hf (e.image g) heg
  have hmap2 : e.map (gEmb.trans f) = (e.image g).map f := by
    rw [← hmap, Finset.map_map]
  exact (congrArg c (Subtype.ext hmap2)).trans hfe

theorem Arrows.iso_iff {k N r : ℕ} {U V : Type*}
    {F : UniformHypergraph k U} {H : UniformHypergraph k V} (φ : F.Iso H) :
    Arrows N F r ↔ Arrows N H r := by
  classical
  have hFH : F.Embeds H :=
    UniformHypergraph.embeds_iff.mpr ⟨φ, UniformHypergraph.isEmbed_iff.mpr
      ⟨φ.injective, UniformHypergraph.isHom_iff.mpr fun e he ↦
        (φ.mem_edges_image_iff (F.edge_card e he)).mp he⟩⟩
  have hHF : H.Embeds F :=
    UniformHypergraph.embeds_iff.mpr ⟨φ.symm, UniformHypergraph.isEmbed_iff.mpr
      ⟨φ.symm.injective, UniformHypergraph.isHom_iff.mpr fun e he ↦
        (φ.symm.mem_edges_image_iff (H.edge_card e he)).mp he⟩⟩
  exact ⟨fun h ↦ h.of_embeds hHF, fun h ↦ h.of_embeds hFH⟩

/-- Ramsey's theorem guarantees the existence of $N$ with $[N] \longrightarrow (H)_r^k$ for every
finite $k$-uniform hypergraph $H$ and $r \ge 1$. -/
theorem exists_arrows {k r : ℕ} {V : Type*} [Finite V] (H : UniformHypergraph k V)
    (hr : 1 ≤ r) : ∃ N : ℕ, Arrows N H r := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have _ : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨N, hRamsey⟩ := Finset.exists_isHypergraphRamsey k (fun _ : Fin r ↦ Fintype.card V)
  refine ⟨N, fun c ↦ ?_⟩
  obtain ⟨i, S, hScard, hSmono⟩ := Finset.isHypergraphRamsey_iff.mp hRamsey c
  have hcardEq : Fintype.card V = Fintype.card S := by simp [hScard]
  let eqv : V ≃ S := Fintype.equivOfCardEq hcardEq
  let f : V ↪ Fin N := eqv.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨i, f, fun e he ↦ ?_⟩
  apply Finset.isUniformMono_iff.mp hSmono (e.map f) ((Finset.card_map f).trans (H.edge_card e he))
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨v, _, rfl⟩
  exact (eqv v).2

theorem arrows_ramseyNumber {k r : ℕ} {V : Type*} [Finite V] (H : UniformHypergraph k V)
    (hr : 1 ≤ r) : Arrows (ramseyNumber H r) H r := by
  rw [ramseyNumber_def]
  exact Nat.sInf_mem (s := {N : ℕ | Arrows N H r}) (exists_arrows H hr)

theorem ramseyNumber_le_iff {k N r : ℕ} {V : Type*} [Finite V] {H : UniformHypergraph k V}
    (hr : 1 ≤ r) : ramseyNumber H r ≤ N ↔ Arrows N H r := by
  refine ⟨fun hle ↦ (arrows_ramseyNumber H hr).of_le hle, fun hN ↦ ?_⟩
  rw [ramseyNumber_def]
  exact Nat.sInf_le hN

theorem lt_ramseyNumber_iff {k N r : ℕ} {V : Type*} [Finite V] {H : UniformHypergraph k V}
    (hr : 1 ≤ r) : N < ramseyNumber H r ↔ ¬ Arrows N H r := by
  rw [← not_iff_not, not_lt, not_not, ramseyNumber_le_iff hr]

/-- If $\lfloor x \rfloor$ does not arrow $H$ in $r \ge 1$ colors for $x \ge 0$, then
$x < R(H; r)$ (and in particular $x \le R(H; r)$). -/
theorem real_lt_ramseyNumber_of_not_arrows_floor {k r : ℕ} {V : Type*} [Finite V]
    {H : UniformHypergraph k V} {x : ℝ} (hx : 0 ≤ x) (hr : 1 ≤ r)
    (hnot : ¬ Arrows ⌊x⌋₊ H r) : x < (ramseyNumber H r : ℝ) := by
  have hlt : ⌊x⌋₊ < ramseyNumber H r := (lt_ramseyNumber_iff hr).mpr hnot
  exact (Nat.floor_lt hx).mp hlt

/-! ### Ordered uniform hypergraphs, reversal, and ordered arrow relations -/

@[expose] public section

/-- A finite linearly ordered $k$-uniform hypergraph $(F, <)$. -/
structure OrderedHypergraph (k : ℕ) : Type (u + 1) where
  /-- Underlying vertex type of the ordered hypergraph. -/
  V : Type u
  /-- Finiteness of the vertex type. -/
  [fintypeV : Fintype V]
  /-- Total linear ordering on the vertex type. -/
  [linearOrderV : LinearOrder V]
  /-- Underlying $k$-uniform hypergraph on `V`. -/
  toUniformHypergraph : UniformHypergraph k V

attribute [scoped instance] OrderedHypergraph.fintypeV OrderedHypergraph.linearOrderV

/-- The edge set of an ordered $k$-uniform hypergraph. -/
def OrderedHypergraph.edges {k : ℕ} (F : OrderedHypergraph.{u} k) : Finset (Finset F.V) :=
  F.toUniformHypergraph.edges

/-- The reversed ordered $k$-uniform hypergraph $(F, <_{\mathrm{rev}})$ obtained by reversing
the vertex linear order via `OrderDual`. -/
def OrderedHypergraph.rev {k : ℕ} (F : OrderedHypergraph.{u} k) : OrderedHypergraph.{u} k where
  V := F.Vᵒᵈ
  toUniformHypergraph := F.toUniformHypergraph.mapEquiv OrderDual.toDual

/-- Underlying bijection `F.rev.V ≃ F.V` forgetting the order reversal. -/
def OrderedHypergraph.revEquiv {k : ℕ} (F : OrderedHypergraph.{u} k) : F.rev.V ≃ F.V :=
  OrderDual.ofDual

end

@[simp]
lemma OrderedHypergraph.edges_mk {k : ℕ} (V : Type u) [Fintype V] [LinearOrder V]
    (H : UniformHypergraph k V) :
    (OrderedHypergraph.mk V H).edges = H.edges := rfl

lemma OrderedHypergraph.edge_card {k : ℕ} (F : OrderedHypergraph.{u} k)
    (e : Finset F.V) (he : e ∈ F.edges) : #e = k :=
  F.toUniformHypergraph.edge_card e he

@[simp]
lemma OrderedHypergraph.rev_V {k : ℕ} (F : OrderedHypergraph.{u} k) : F.rev.V = F.Vᵒᵈ := rfl

@[simp]
lemma OrderedHypergraph.mem_rev_edges_iff {k : ℕ} (F : OrderedHypergraph.{u} k)
    (e : Finset F.rev.V) :
    e ∈ F.rev.edges ↔ e.map F.revEquiv.toEmbedding ∈ F.edges :=
  UniformHypergraph.mem_mapEquiv_edges_iff

/-- An order-embedding `f : F.V ↪o G.V` is an ordered hypergraph embedding if it maps every edge
of `F` to an edge of `G`. -/
def IsOrdEmbed {k : ℕ} (F : OrderedHypergraph.{u} k) (G : OrderedHypergraph.{v} k)
    (f : F.V ↪o G.V) : Prop :=
  ∀ ⦃e : Finset F.V⦄, e ∈ F.edges → e.map f.toEmbedding ∈ G.edges

@[simp]
lemma isOrdEmbed_iff {k : ℕ} {F : OrderedHypergraph.{u} k} {G : OrderedHypergraph.{v} k}
    {f : F.V ↪o G.V} :
    IsOrdEmbed F G f ↔ ∀ ⦃e : Finset F.V⦄, e ∈ F.edges → e.map f.toEmbedding ∈ G.edges := Iff.rfl

/-- `OrdEmbeds F G` states that `F` is isomorphic as an ordered hypergraph to an ordered
subhypergraph of `G`. -/
def OrdEmbeds {k : ℕ} (F : OrderedHypergraph.{u} k) (G : OrderedHypergraph.{v} k) : Prop :=
  ∃ f : F.V ↪o G.V, IsOrdEmbed F G f

@[simp]
lemma ordEmbeds_iff {k : ℕ} {F : OrderedHypergraph.{u} k} {G : OrderedHypergraph.{v} k} :
    OrdEmbeds F G ↔ ∃ f : F.V ↪o G.V, IsOrdEmbed F G f := Iff.rfl

@[refl]
theorem OrdEmbeds.refl {k : ℕ} (F : OrderedHypergraph.{u} k) : OrdEmbeds F F :=
  ⟨RelEmbedding.refl _, fun _ he ↦ by simpa using he⟩

theorem OrdEmbeds.trans {k : ℕ} {F : OrderedHypergraph.{u} k} {G : OrderedHypergraph.{v} k}
    {H : OrderedHypergraph.{w} k} (hFG : OrdEmbeds F G) (hGH : OrdEmbeds G H) :
    OrdEmbeds F H := by
  rcases hFG with ⟨f, hf⟩
  rcases hGH with ⟨g, hg⟩
  refine ⟨f.trans g, fun e he ↦ ?_⟩
  have h1 := hg (hf he)
  have hmap : e.map (f.trans g).toEmbedding = (e.map f.toEmbedding).map g.toEmbedding := by
    rw [Finset.map_map]
    rfl
  rwa [hmap]

theorem OrdEmbeds.rev {k : ℕ} {F : OrderedHypergraph.{u} k} {G : OrderedHypergraph.{v} k}
    (h : OrdEmbeds F G) : OrdEmbeds F.rev G.rev := by
  rcases h with ⟨f, hf⟩
  let fRev : F.rev.V ↪o G.rev.V := f.dual
  refine ⟨fRev, fun e he ↦ ?_⟩
  rw [OrderedHypergraph.mem_rev_edges_iff] at he ⊢
  have h1 := hf he
  have hmap :
      (e.map fRev.toEmbedding).map G.revEquiv.toEmbedding =
        (e.map F.revEquiv.toEmbedding).map f.toEmbedding := by
    rw [Finset.map_map, Finset.map_map]
    rfl
  rwa [hmap]

theorem OrdEmbeds.embeds {k : ℕ} {F : OrderedHypergraph.{u} k} {G : OrderedHypergraph.{v} k}
    [DecidableEq G.V] (h : OrdEmbeds F G) :
    F.toUniformHypergraph.Embeds G.toUniformHypergraph := by
  rcases h with ⟨f, hf⟩
  refine UniformHypergraph.embeds_iff.mpr ⟨f, UniformHypergraph.isEmbed_iff.mpr
    ⟨f.injective, UniformHypergraph.isHom_iff.mpr fun e he ↦ ?_⟩⟩
  change e.image f ∈ G.edges
  simpa [Finset.map_eq_image] using hf he

/-- An order-embedding `f : F.V ↪o W` embeds `F` monochromatically in color `i` under `c`. -/
def IsMonoOrdCopy {k : ℕ} {W κ : Type*} [LinearOrder W] (F : OrderedHypergraph.{u} k)
    (c : {e : Finset W // #e = k} → κ) (i : κ) (f : F.V ↪o W) : Prop :=
  ∀ (e : Finset F.V) (he : e ∈ F.edges),
    c ⟨e.map f.toEmbedding, (Finset.card_map f.toEmbedding).trans (F.edge_card e he)⟩ = i

@[simp]
lemma isMonoOrdCopy_iff {k : ℕ} {W κ : Type*} [LinearOrder W] {F : OrderedHypergraph.{u} k}
    {c : {e : Finset W // #e = k} → κ} {i : κ} {f : F.V ↪o W} :
    IsMonoOrdCopy F c i f ↔
      ∀ (e : Finset F.V) (he : e ∈ F.edges),
        c ⟨e.map f.toEmbedding, (Finset.card_map f.toEmbedding).trans (F.edge_card e he)⟩ = i :=
  Iff.rfl

/-- A coloring `c` of the `k`-subsets of `W` contains a monochromatic ordered copy of `F` in
color `i`. -/
def ContainsMonoOrdCopy {k : ℕ} {W κ : Type*} [LinearOrder W] (F : OrderedHypergraph.{u} k)
    (c : {e : Finset W // #e = k} → κ) (i : κ) : Prop :=
  ∃ f : F.V ↪o W, IsMonoOrdCopy F c i f

@[simp]
lemma containsMonoOrdCopy_iff {k : ℕ} {W κ : Type*} [LinearOrder W] {F : OrderedHypergraph.{u} k}
    {c : {e : Finset W // #e = k} → κ} {i : κ} :
    ContainsMonoOrdCopy F c i ↔ ∃ f : F.V ↪o W, IsMonoOrdCopy F c i f := Iff.rfl

theorem ContainsMonoOrdCopy.of_ordEmbeds {k : ℕ} {W κ : Type*} [LinearOrder W]
    {F : OrderedHypergraph.{u} k} {G : OrderedHypergraph.{v} k}
    {c : {e : Finset W // #e = k} → κ} {i : κ}
    (hemb : OrdEmbeds F G) (hG : ContainsMonoOrdCopy G c i) :
    ContainsMonoOrdCopy F c i := by
  rcases hemb with ⟨g, hg⟩
  rcases hG with ⟨f, hf⟩
  refine ⟨g.trans f, fun e he ↦ ?_⟩
  have hge : e.map g.toEmbedding ∈ G.edges := hg he
  have hfe := hf (e.map g.toEmbedding) hge
  have hmap : e.map (g.trans f).toEmbedding = (e.map g.toEmbedding).map f.toEmbedding := by
    ext x
    simp
  exact (congrArg c (Subtype.ext hmap)).trans hfe

theorem ContainsMonoOrdCopy.of_castLE {k N₁ N₂ : ℕ} {κ : Type*}
    {F : OrderedHypergraph.{u} k} {c : {e : Finset (Fin N₂) // #e = k} → κ} {i : κ}
    (hN : N₁ ≤ N₂)
    (h : ContainsMonoOrdCopy F
      (fun e : {e : Finset (Fin N₁) // #e = k} ↦
        c ⟨e.1.map (Fin.castLEOrderEmb hN).toEmbedding, (Finset.card_map _).trans e.2⟩) i) :
    ContainsMonoOrdCopy F c i := by
  rcases h with ⟨f, hf⟩
  refine ⟨f.trans (Fin.castLEOrderEmb hN), fun e he ↦ ?_⟩
  have hfe := hf e he
  have hmap : e.map (f.trans (Fin.castLEOrderEmb hN)).toEmbedding =
      (e.map f.toEmbedding).map (Fin.castLEOrderEmb hN).toEmbedding := by
    ext x
    simp
  exact (congrArg c (Subtype.ext hmap)).trans hfe

/-- Ordered hypergraph Ramsey arrow relation $[N] \longrightarrow (F, <)_r^k$: every $r$-coloring
of the $k$-element subsets of `Fin N` yields a monochromatic ordered copy of `F`. -/
def ArrowsOrd {k : ℕ} (N : ℕ) (F : OrderedHypergraph.{u} k) (r : ℕ) : Prop :=
  ∀ c : {e : Finset (Fin N) // #e = k} → Fin r, ∃ i : Fin r, ContainsMonoOrdCopy F c i

@[simp]
lemma arrowsOrd_iff {k N r : ℕ} {F : OrderedHypergraph.{u} k} :
    ArrowsOrd N F r ↔
      ∀ c : {e : Finset (Fin N) // #e = k} → Fin r, ∃ i : Fin r, ContainsMonoOrdCopy F c i :=
  Iff.rfl

/-- Universal vertex-ordering arrow relation $H \to_{\mathrm{ord}} \mathcal{F}$: every linear
ordering of $V$ turns $H$ into an ordered hypergraph containing some member of $\mathcal{F}$ as an
ordered subhypergraph. -/
def OrdArrows {k : ℕ} {V : Type v} [Fintype V] (H : UniformHypergraph k V)
    (ℱ : Set (OrderedHypergraph.{u} k)) : Prop :=
  ∀ (ord : LinearOrder V), ∃ F ∈ ℱ, OrdEmbeds F (@OrderedHypergraph.mk k V _ ord H)

@[simp]
lemma ordArrows_iff {k : ℕ} {V : Type v} [Fintype V] {H : UniformHypergraph k V}
    {ℱ : Set (OrderedHypergraph.{u} k)} :
    OrdArrows H ℱ ↔
      ∀ (ord : LinearOrder V), ∃ F ∈ ℱ, OrdEmbeds F (@OrderedHypergraph.mk k V _ ord H) := Iff.rfl

theorem OrdArrows.mono {k : ℕ} {V : Type v} [Fintype V] {H : UniformHypergraph k V}
    {ℱ₁ ℱ₂ : Set (OrderedHypergraph.{u} k)} (h : OrdArrows H ℱ₁) (hsub : ℱ₁ ⊆ ℱ₂) :
    OrdArrows H ℱ₂ :=
  fun ord ↦ let ⟨F, hF, hemb⟩ := h ord; ⟨F, hsub hF, hemb⟩

/-- If `H` embeds into `H'` (for instance, obtained by adding isolated vertices), then
`OrdArrows H ℱ` transfers to `OrdArrows H' ℱ`. -/
theorem OrdArrows.of_isEmbed {k : ℕ} {V : Type v} {W : Type w} [Fintype V] [Fintype W]
    {H : UniformHypergraph k V} {H' : UniformHypergraph k W} {ℱ : Set (OrderedHypergraph.{u} k)}
    (f : V ↪ W) (hf : ∀ ⦃e : Finset V⦄, e ∈ H.edges → e.map f ∈ H'.edges)
    (h : OrdArrows H ℱ) : OrdArrows H' ℱ := by
  intro ordW
  let ordV : LinearOrder V := LinearOrder.lift' f f.injective
  let Hord : OrderedHypergraph k := @OrderedHypergraph.mk k V _ ordV H
  obtain ⟨F, hF, g, hg⟩ := h ordV
  let fOrd : Hord.V ↪o W :=
    { toEmbedding := f
      map_rel_iff' := Iff.rfl }
  refine ⟨F, hF, g.trans fOrd, fun e he ↦ ?_⟩
  have hge : e.map g.toEmbedding ∈ H.edges := hg he
  have hfe : (e.map g.toEmbedding).map f ∈ H'.edges := hf hge
  have hmap : e.map (g.trans fOrd).toEmbedding = (e.map g.toEmbedding).map f := by
    ext x
    simp [fOrd]
  rwa [hmap]

/-- If `H →_ord ℱ₁`, `H →_ord ℱ₂`, and there exists an `r`-coloring of `[N]^{(k)}` in which no
single color class contains both a member of `ℱ₁` and a member of `ℱ₂`, then `[N] ↛ (H)_r^k`. -/
theorem not_arrows_of_ordArrows {k N r : ℕ} {V : Type v} [Fintype V]
    {H : UniformHypergraph k V} {ℱ₁ ℱ₂ : Set (OrderedHypergraph.{u} k)}
    (h₁ : OrdArrows H ℱ₁) (h₂ : OrdArrows H ℱ₂)
    (hcol : ∃ c : {e : Finset (Fin N) // #e = k} → Fin r,
      ∀ i : Fin r, ¬ ((∃ F₁ ∈ ℱ₁, ContainsMonoOrdCopy F₁ c i) ∧
        (∃ F₂ ∈ ℱ₂, ContainsMonoOrdCopy F₂ c i))) :
    ¬ Arrows N H r := by
  rcases hcol with ⟨c, hc⟩
  intro hArr
  obtain ⟨i, f, hf⟩ := hArr c
  let ordV : LinearOrder V := LinearOrder.lift' f f.injective
  let Hord : OrderedHypergraph k := @OrderedHypergraph.mk k V _ ordV H
  let fOrd : Hord.V ↪o Fin N :=
    { toEmbedding := f
      map_rel_iff' := Iff.rfl }
  obtain ⟨F₁, hF₁, g₁, hg₁⟩ := h₁ ordV
  obtain ⟨F₂, hF₂, g₂, hg₂⟩ := h₂ ordV
  apply hc i
  refine ⟨⟨F₁, hF₁, g₁.trans fOrd, fun e he ↦ ?_⟩,
    ⟨F₂, hF₂, g₂.trans fOrd, fun e he ↦ ?_⟩⟩
  · have hge : e.map g₁.toEmbedding ∈ H.edges := hg₁ he
    have hfe := hf (e.map g₁.toEmbedding) hge
    have hmap : e.map (g₁.trans fOrd).toEmbedding = (e.map g₁.toEmbedding).map f := by
      ext x
      simp [fOrd]
    exact (congrArg c (Subtype.ext hmap)).trans hfe
  · have hge : e.map g₂.toEmbedding ∈ H.edges := hg₂ he
    have hfe := hf (e.map g₂.toEmbedding) hge
    have hmap : e.map (g₂.trans fOrd).toEmbedding = (e.map g₂.toEmbedding).map f := by
      ext x
      simp [fOrd]
    exact (congrArg c (Subtype.ext hmap)).trans hfe

/-! ### Index family $\Omega_I$ and families $\mathcal{F}_I^{(k)}(n)$, $\mathcal{F}_I^*(n, k)$,
and $\mathcal{G}_I^{(k)}(n)$ -/

/-- The index family $\Omega_I := \{2, \ldots, n\}^{(k-1)} \cup \{I\}$. -/
def omegaSet (k n : ℕ) (I : Finset ℕ) : Finset (Finset ℕ) :=
  insert I ((Finset.Icc 2 n).powersetCard (k - 1))

@[simp]
lemma mem_omegaSet_iff {k n : ℕ} {I J : Finset ℕ} :
    J ∈ omegaSet k n I ↔ J = I ∨ J ∈ (Finset.Icc 2 n).powersetCard (k - 1) := by
  simp [omegaSet]

lemma self_mem_omegaSet (k n : ℕ) (I : Finset ℕ) : I ∈ omegaSet k n I := by
  simp [omegaSet]

lemma notMem_powersetCard_Icc_two_of_one_mem {k n : ℕ} {I : Finset ℕ} (h1 : 1 ∈ I) :
    I ∉ (Finset.Icc 2 n).powersetCard (k - 1) := by
  rw [Finset.mem_powersetCard]
  intro h
  have := Finset.mem_Icc.mp (h.1 h1)
  omega

lemma card_omegaSet {k n : ℕ} {I : Finset ℕ} (hn : 1 ≤ n) (h1 : 1 ∈ I) :
    #(omegaSet k n I) = (n - 1).choose (k - 1) + 1 := by
  have hIcc : #(Finset.Icc 2 n) = n - 1 := by
    rw [Nat.card_Icc]
    omega
  rw [omegaSet, Finset.card_insert_of_notMem (notMem_powersetCard_Icc_two_of_one_mem h1),
    Finset.card_powersetCard, hIcc]

lemma subset_Icc_one_of_mem_omegaSet {k n : ℕ} {I J : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 n) (hJ : J ∈ omegaSet k n I) :
    J ⊆ Finset.Icc 1 n := by
  rcases mem_omegaSet_iff.mp hJ with rfl | hJ2
  · exact hI
  · exact (Finset.mem_powersetCard.mp hJ2).1.trans (Finset.Icc_subset_Icc_left (by omega))

lemma card_of_mem_omegaSet {k n : ℕ} {I J : Finset ℕ}
    (hIcard : #I = k - 1) (hJ : J ∈ omegaSet k n I) :
    #J = k - 1 := by
  rcases mem_omegaSet_iff.mp hJ with rfl | hJ2
  · exact hIcard
  · exact (Finset.mem_powersetCard.mp hJ2).2

/-- The family $\mathcal{F}_I^{(k)}(n)$ of ordered $k$-uniform hypergraphs $(F, <)$: a finite
linearly ordered $k$-graph $F$ belongs to `FFamily k n I` when there exist distinguished vertices
$x_0 < x_1 < \cdots < x_n$ and auxiliary vertices $x_J$ ($J \in \Omega_I$) with $x_I = x_0$ and
$x_0 \le x_J \le x_1$ for all $J \in \{2, \ldots, n\}^{(k-1)}$, exhausting $V(F)$ and forming the
edges $\{x_J\} \cup \{x_j : j \in J\}$ for $J \in \Omega_I$. -/
def FFamily (k n : ℕ) (I : Finset ℕ) : Set (OrderedHypergraph.{u} k) :=
  {F | ∃ (x : ℕ → F.V) (xAux : Finset ℕ → F.V),
    (∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j) ∧
    xAux I = x 0 ∧
    (∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      x 0 ≤ xAux J ∧ xAux J ≤ x 1) ∧
    (Finset.univ : Finset F.V) =
      (by classical exact (Finset.Iic n).image x ∪ (omegaSet k n I).image xAux) ∧
    F.edges =
      (by classical exact (omegaSet k n I).image (fun J ↦ insert (xAux J) (J.image x)))}

lemma mem_FFamily_iff {k n : ℕ} {I : Finset ℕ} {F : OrderedHypergraph.{u} k} :
    F ∈ FFamily.{u} k n I ↔
      ∃ (x : ℕ → F.V) (xAux : Finset ℕ → F.V),
        (∀ ⦃i j : ℕ⦄, i < j → j ≤ n → x i < x j) ∧
        xAux I = x 0 ∧
        (∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
          x 0 ≤ xAux J ∧ xAux J ≤ x 1) ∧
        (Finset.univ : Finset F.V) =
          (by classical exact (Finset.Iic n).image x ∪ (omegaSet k n I).image xAux) ∧
        F.edges =
          (by classical exact (omegaSet k n I).image (fun J ↦ insert (xAux J) (J.image x))) :=
  Iff.rfl

/-- The reversed family $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ of ordered $k$-uniform hypergraphs
$(F, <)$ whose order-reversal $(F, <_{\mathrm{rev}})$ belongs to $\mathcal{F}_I^{(k)}(n)$. -/
def revFFamily (k n : ℕ) (I : Finset ℕ) : Set (OrderedHypergraph.{u} k) :=
  {F | F.rev ∈ FFamily.{u} k n I}

@[simp]
lemma mem_revFFamily_iff {k n : ℕ} {I : Finset ℕ} {F : OrderedHypergraph.{u} k} :
    F ∈ revFFamily.{u} k n I ↔ F.rev ∈ FFamily.{u} k n I := Iff.rfl

/-- If $F \in \mathcal{F}_I^{(k)}(n)$, then
$F^{\mathrm{rev}} \in \mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$. -/
theorem rev_mem_revFFamily_of_mem_FFamily {k n : ℕ} {I : Finset ℕ}
    {F : OrderedHypergraph.{u} k} (hF : F ∈ FFamily.{u} k n I) :
    F.rev ∈ revFFamily.{u} k n I := by
  classical
  rcases mem_FFamily_iff.mp hF with ⟨x, xAux, hmono, hxI, hxAux, huniv, hedges⟩
  let toRev2 : F.V ≃ F.rev.rev.V := (F.rev.revEquiv.trans F.revEquiv).symm
  rw [mem_revFFamily_iff, mem_FFamily_iff]
  refine ⟨fun i ↦ toRev2 (x i), fun J ↦ toRev2 (xAux J), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hjn
    exact hmono hij hjn
  · exact congrArg toRev2 hxI
  · intro J hJ
    exact hxAux hJ
  · ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image]
    have hv : toRev2.symm v ∈ (Finset.Iic n).image x ∪ (omegaSet k n I).image xAux := by
      rw [← huniv]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hv with hv1 | hv2
    · left
      rcases Finset.mem_image.mp hv1 with ⟨i, hi, hxi⟩
      exact ⟨i, hi, by simpa [hxi] using toRev2.apply_symm_apply v⟩
    · right
      rcases Finset.mem_image.mp hv2 with ⟨J, hJ, hxJ⟩
      exact ⟨J, hJ, by simpa [hxJ] using toRev2.apply_symm_apply v⟩
  · ext e
    rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
      Finset.map_map, hedges]
    have hmapEq :
        e.map (F.rev.revEquiv.toEmbedding.trans F.revEquiv.toEmbedding) =
          e.map toRev2.symm.toEmbedding := rfl
    rw [hmapEq]
    have himg : ∀ J : Finset ℕ,
        insert (toRev2 (xAux J)) (J.image (fun i ↦ toRev2 (x i))) =
          (insert (xAux J) (J.image x)).map toRev2.toEmbedding := by
      intro J
      rw [Finset.map_insert, Finset.map_eq_image, Finset.image_image]
      rfl
    have hrefl1 : toRev2.symm.toEmbedding.trans toRev2.toEmbedding = .refl _ := by
      ext v
      exact toRev2.apply_symm_apply v
    have hrefl2 : toRev2.toEmbedding.trans toRev2.symm.toEmbedding = .refl _ := by
      ext v
      exact toRev2.symm_apply_apply v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨J, hJ, hEq⟩
      refine ⟨J, hJ, ?_⟩
      rw [himg J, hEq, Finset.map_map, hrefl1, Finset.map_refl]
    · rintro ⟨J, hJ, rfl⟩
      refine ⟨J, hJ, ?_⟩
      rw [himg J, Finset.map_map, hrefl2, Finset.map_refl]

/-- The family $\mathcal{F}_I^*(n, k)$ of ordered $k$-uniform hypergraphs containing both a member
of $\mathcal{F}_I^{(k)}(n)$ and a member of $\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ as ordered
subhypergraphs. -/
def FStar (k n : ℕ) (I : Finset ℕ) : Set (OrderedHypergraph.{u} k) :=
  {F | (∃ F₁ ∈ FFamily.{u} k n I, OrdEmbeds F₁ F) ∧
       (∃ F₂ ∈ revFFamily.{u} k n I, OrdEmbeds F₂ F)}

@[simp]
lemma mem_FStar_iff {k n : ℕ} {I : Finset ℕ} {F : OrderedHypergraph.{u} k} :
    F ∈ FStar.{u} k n I ↔
      (∃ F₁ ∈ FFamily.{u} k n I, OrdEmbeds F₁ F) ∧
      (∃ F₂ ∈ revFFamily.{u} k n I, OrdEmbeds F₂ F) := Iff.rfl

/-- Equivalence of `F ∈ FStar k n I` with the existence of $F_1, F_2 \in \mathcal{F}_I^{(k)}(n)$
such that both $F_1$ and $F_2^{\mathrm{rev}}$ embed into $F$ as ordered subhypergraphs. -/
theorem mem_FStar_iff_exists_rev {k n : ℕ} {I : Finset ℕ} {F : OrderedHypergraph.{u} k} :
    F ∈ FStar.{u} k n I ↔
      ∃ F₁ ∈ FFamily.{u} k n I, ∃ F₂ ∈ FFamily.{u} k n I,
        OrdEmbeds F₁ F ∧ OrdEmbeds F₂.rev F := by
  rw [mem_FStar_iff]
  constructor
  · rintro ⟨⟨F₁, hF₁, hemb₁⟩, ⟨F₂, hF₂, hemb₂⟩⟩
    rw [mem_revFFamily_iff] at hF₂
    refine ⟨F₁, hF₁, F₂.rev, hF₂, hemb₁, ?_⟩
    let rev2Emb : F₂.rev.rev.V ↪o F₂.V :=
      { toEmbedding := (F₂.rev.revEquiv.trans F₂.revEquiv).toEmbedding
        map_rel_iff' := Iff.rfl }
    refine OrdEmbeds.trans ⟨rev2Emb, ?_⟩ hemb₂
    intro e he
    rw [OrderedHypergraph.mem_rev_edges_iff, OrderedHypergraph.mem_rev_edges_iff,
      Finset.map_map] at he
    exact he
  · rintro ⟨F₁, hF₁, F₂, hF₂, hemb₁, hemb₂⟩
    exact ⟨⟨F₁, hF₁, hemb₁⟩, ⟨F₂.rev, rev_mem_revFFamily_of_mem_FFamily hF₂, hemb₂⟩⟩

/-- The strict subfamily $\mathcal{G}_I^{(k)}(n)$ of ordered $k$-uniform hypergraphs $(G, <)$ in
which all vertices $\{x_J : J \in \Omega_I\}$ and $\{x_1, \ldots, x_n\}$ are pairwise distinct and
satisfy $x_I < x_J < x_1 < \cdots < x_n$ for all $J \in \Omega_I \setminus \{I\}$. -/
def GFamily (k n : ℕ) (I : Finset ℕ) : Set (OrderedHypergraph.{u} k) :=
  {G | ∃ (x : ℕ → G.V) (xAux : Finset ℕ → G.V),
    (∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ n → x i < x j) ∧
    Set.InjOn xAux (omegaSet k n I : Set (Finset ℕ)) ∧
    xAux I < x 1 ∧
    (∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
      xAux I < xAux J ∧ xAux J < x 1) ∧
    (Finset.univ : Finset G.V) =
      (by classical exact (Finset.Icc 1 n).image x ∪ (omegaSet k n I).image xAux) ∧
    G.edges =
      (by classical exact (omegaSet k n I).image (fun J ↦ insert (xAux J) (J.image x)))}

lemma mem_GFamily_iff {k n : ℕ} {I : Finset ℕ} {G : OrderedHypergraph.{u} k} :
    G ∈ GFamily.{u} k n I ↔
      ∃ (x : ℕ → G.V) (xAux : Finset ℕ → G.V),
        (∀ ⦃i j : ℕ⦄, 1 ≤ i → i < j → j ≤ n → x i < x j) ∧
        Set.InjOn xAux (omegaSet k n I : Set (Finset ℕ)) ∧
        xAux I < x 1 ∧
        (∀ ⦃J : Finset ℕ⦄, J ∈ (Finset.Icc 2 n).powersetCard (k - 1) →
          xAux I < xAux J ∧ xAux J < x 1) ∧
        (Finset.univ : Finset G.V) =
          (by classical exact (Finset.Icc 1 n).image x ∪ (omegaSet k n I).image xAux) ∧
        G.edges =
          (by classical exact (omegaSet k n I).image (fun J ↦ insert (xAux J) (J.image x))) :=
  Iff.rfl

/-- The reversed family $\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$ of ordered $k$-uniform hypergraphs
whose order-reversal belongs to $\mathcal{G}_I^{(k)}(n)$. -/
def revGFamily (k n : ℕ) (I : Finset ℕ) : Set (OrderedHypergraph.{u} k) :=
  {G | G.rev ∈ GFamily.{u} k n I}

@[simp]
lemma mem_revGFamily_iff {k n : ℕ} {I : Finset ℕ} {G : OrderedHypergraph.{u} k} :
    G ∈ revGFamily.{u} k n I ↔ G.rev ∈ GFamily.{u} k n I := Iff.rfl

/-- Every member of $\mathcal{G}_I^{(k)}(n)$ is a member of $\mathcal{F}_I^{(k)}(n)$ (setting the
distinguished minimum vertex $x_0 := x_I$). -/
theorem GFamily_subset_FFamily {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    GFamily.{u} k n I ⊆ FFamily.{u} k n I := by
  classical
  intro G hG
  rcases mem_GFamily_iff.mp hG with ⟨x, xAux, hmono, _, hxI_lt_x1, hxAux, huniv, hedges⟩
  rw [mem_FFamily_iff]
  let x' : ℕ → G.V := fun i ↦ if i = 0 then xAux I else x i
  refine ⟨x', xAux, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij hjn
    by_cases hi : i = 0
    · subst hi
      have hj0 : j ≠ 0 := by omega
      simp only [x', ↓reduceIte, hj0]
      by_cases hj1 : j = 1
      · subst hj1
        exact hxI_lt_x1
      · exact hxI_lt_x1.trans (hmono le_rfl (by omega) hjn)
    · have hj0 : j ≠ 0 := by omega
      simp only [x', hi, hj0, ↓reduceIte]
      exact hmono (by omega) hij hjn
  · simp [x']
  · intro J hJ
    have hj0 : (1 : ℕ) ≠ 0 := by decide
    simp only [x', ↓reduceIte, hj0]
    exact ⟨(hxAux hJ).1.le, (hxAux hJ).2.le⟩
  · rw [huniv]
    ext v
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, Finset.mem_Iic]
    constructor
    · rintro (⟨i, ⟨hi1, hin⟩, rfl⟩ | ⟨J, hJ, rfl⟩)
      · left
        exact ⟨i, hin, by simp [x', Nat.ne_of_gt hi1]⟩
      · right
        exact ⟨J, hJ, rfl⟩
    · rintro (⟨i, hin, rfl⟩ | ⟨J, hJ, rfl⟩)
      · by_cases hi0 : i = 0
        · subst hi0
          right
          exact ⟨I, self_mem_omegaSet k n I, by simp [x']⟩
        · left
          exact ⟨i, ⟨by omega, hin⟩, by simp [x', hi0]⟩
      · right
        exact ⟨J, hJ, rfl⟩
  · rw [hedges]
    refine Finset.image_congr fun J hJ ↦ ?_
    congr 1
    refine Finset.image_congr fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp (subset_Icc_one_of_mem_omegaSet hI hJ hj)).1
    simp [x', Nat.ne_of_gt hj1]

/-- Every member of $\mathrm{rev}\,\mathcal{G}_I^{(k)}(n)$ is a member of
$\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$. -/
theorem revGFamily_subset_revFFamily {k n : ℕ} {I : Finset ℕ} (hI : I ⊆ Finset.Icc 1 n) :
    revGFamily.{u} k n I ⊆ revFFamily.{u} k n I :=
  fun _ hG ↦ GFamily_subset_FFamily hI hG

/-- Every member $G \in \mathcal{G}_I^{(k)}(n)$ is a partial Steiner $(k, k - 1)$-system on
$n + \binom{n - 1}{k - 1} + 1$ vertices with $\binom{n - 1}{k - 1} + 1$ edges. -/
theorem mem_GFamily_card_and_isPartialSteinerSystem {k n : ℕ} {I : Finset ℕ}
    (_hk : 2 ≤ k) (hn : 1 ≤ n) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) (h1 : 1 ∈ I)
    {G : OrderedHypergraph.{u} k} (hG : G ∈ GFamily.{u} k n I) :
    Fintype.card G.V = n + ((n - 1).choose (k - 1) + 1) ∧
    #G.edges = (n - 1).choose (k - 1) + 1 ∧
    IsPartialSteinerSystem (k - 1) G.toUniformHypergraph := by
  classical
  rcases mem_GFamily_iff.mp hG with ⟨x, xAux, hmono, hinjAux, hxI_lt_x1, hxAux, huniv, hedges⟩
  obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
  have hxInj : Set.InjOn x (Finset.Icc 1 n : Set ℕ) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd hij (ne_of_lt (hmono hi.1 hlt hj.2))
    · rfl
    · exact absurd hij (ne_of_gt (hmono hj.1 hgt hi.2))
  have hAux_lt_x : ∀ J ∈ omegaSet k n I, ∀ i ∈ Finset.Icc 1 n, xAux J < x i := by
    intro J hJ i hi
    rw [Finset.mem_Icc] at hi
    have hlt1 : xAux J < x 1 := by
      rcases mem_omegaSet_iff.mp hJ with rfl | hJ2
      · exact hxI_lt_x1
      · exact (hxAux hJ2).2
    rcases eq_or_lt_of_le hi.1 with rfl | h1i
    · exact hlt1
    · exact hlt1.trans (hmono le_rfl h1i hi.2)
  have hdisj : Disjoint ((Finset.Icc 1 n).image x) ((omegaSet k n I).image xAux) := by
    rw [Finset.disjoint_left]
    intro v hvx hvAux
    rcases Finset.mem_image.mp hvx with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hvAux with ⟨J, hJ, hEq⟩
    exact ne_of_lt (hAux_lt_x J hJ i hi) hEq
  have hVcard : Fintype.card G.V = n + ((n - 1).choose (k - 1) + 1) := by
    rw [← Finset.card_univ, huniv, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hxInj, Finset.card_image_of_injOn hinjAux,
      Nat.card_Icc, card_omegaSet hn h1]
    omega
  have hedgeInj : Set.InjOn (fun J ↦ insert (xAux J) (J.image x))
      (omegaSet k n I : Set (Finset ℕ)) := by
    intro J₁ hJ₁ J₂ hJ₂ hEq
    rw [Finset.mem_coe] at hJ₁ hJ₂
    have hEq' : insert (xAux J₁) (J₁.image x) = insert (xAux J₂) (J₂.image x) := hEq
    have hmem : xAux J₁ ∈ insert (xAux J₂) (J₂.image x) := by
      rw [← hEq']
      exact Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem with hAuxEq | himg
    · exact hinjAux hJ₁ hJ₂ hAuxEq
    · rcases Finset.mem_image.mp himg with ⟨j, hj, hjEq⟩
      have hjIcc := subset_Icc_one_of_mem_omegaSet hIsub hJ₂ hj
      exact absurd hjEq.symm (ne_of_lt (hAux_lt_x J₁ hJ₁ j hjIcc))
  have hEcard : #G.edges = (n - 1).choose (k - 1) + 1 := by
    rw [hedges, Finset.card_image_of_injOn hedgeInj, card_omegaSet hn h1]
  refine ⟨hVcard, hEcard, ?_⟩
  rw [isPartialSteinerSystem_iff_card_inter_lt]
  intro e₁ he₁ e₂ he₂ hne
  change e₁ ∈ G.edges at he₁
  change e₂ ∈ G.edges at he₂
  rw [hedges] at he₁ he₂
  rcases Finset.mem_image.mp he₁ with ⟨J₁, hJ₁, rfl⟩
  rcases Finset.mem_image.mp he₂ with ⟨J₂, hJ₂, rfl⟩
  have hJne : J₁ ≠ J₂ := fun hEq ↦ hne (by rw [hEq])
  have hinter : (insert (xAux J₁) (J₁.image x)) ∩ (insert (xAux J₂) (J₂.image x)) =
      (J₁ ∩ J₂).image x := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro ⟨rfl | ⟨i₁, hi₁, rfl⟩, h2⟩
      · rcases h2 with hAuxEq | ⟨i₂, hi₂, hEq⟩
        · exact absurd (hinjAux hJ₁ hJ₂ hAuxEq) hJne
        · have hi₂Icc := subset_Icc_one_of_mem_omegaSet hIsub hJ₂ hi₂
          exact absurd hEq.symm (ne_of_lt (hAux_lt_x J₁ hJ₁ i₂ hi₂Icc))
      · rcases h2 with hEq | ⟨i₂, hi₂, hEq⟩
        · have hi₁Icc := subset_Icc_one_of_mem_omegaSet hIsub hJ₁ hi₁
          exact absurd hEq (ne_of_gt (hAux_lt_x J₂ hJ₂ i₁ hi₁Icc))
        · have hi₁Icc := subset_Icc_one_of_mem_omegaSet hIsub hJ₁ hi₁
          have hi₂Icc := subset_Icc_one_of_mem_omegaSet hIsub hJ₂ hi₂
          have hiEq : i₁ = i₂ := hxInj hi₁Icc hi₂Icc hEq.symm
          exact ⟨i₁, ⟨hi₁, hiEq ▸ hi₂⟩, rfl⟩
    · rintro ⟨i, ⟨hi₁, hi₂⟩, rfl⟩
      exact ⟨Or.inr ⟨i, hi₁, rfl⟩, Or.inr ⟨i, hi₂, rfl⟩⟩
  rw [hinter]
  have hsubIcc : ((J₁ ∩ J₂ : Finset ℕ) : Set ℕ) ⊆ Finset.Icc 1 n := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_inter] at hi
    exact subset_Icc_one_of_mem_omegaSet hIsub hJ₁ hi.1
  rw [Finset.card_image_of_injOn (hxInj.mono hsubIcc)]
  have hcard₁ : #J₁ = k - 1 := card_of_mem_omegaSet hIcard hJ₁
  have hcard₂ : #J₂ = k - 1 := card_of_mem_omegaSet hIcard hJ₂
  by_contra! hge
  have hle₁ : #(J₁ ∩ J₂) ≤ #J₁ := Finset.card_le_card Finset.inter_subset_left
  have hEqCard : #(J₁ ∩ J₂) = #J₁ := by omega
  have hEqInter : J₁ ∩ J₂ = J₁ :=
    Finset.eq_of_subset_of_card_le (s := J₁ ∩ J₂) (t := J₁)
      Finset.inter_subset_left (by omega)
  have hsub₁ : J₁ ⊆ J₂ := hEqInter ▸ Finset.inter_subset_right
  have hEqJ : J₁ = J₂ := Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  exact hJne hEqJ

/-- Canonical $(n + 1)$-vertex member of $\mathcal{F}_I^{(k)}(n)$ on `Fin (n + 1)` obtained by
setting $x_i = i$ for $0 \le i \le n$ and $x_J = 0$ for all $J \in \Omega_I$. -/
@[expose]
def canonicalMinFFamily {k n : ℕ} {I : Finset ℕ}
    (hk : 1 ≤ k) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) :
    OrderedHypergraph.{0} k where
  V := Fin (n + 1)
  toUniformHypergraph :=
    { edges := (omegaSet k n I).image (fun J ↦
        insert (0 : Fin (n + 1)) (J.image (fun j ↦ Fin.ofNat (n + 1) j)))
      edge_card := by
        obtain ⟨hIsub, hIcard⟩ := Finset.mem_powersetCard.mp hI
        intro e he
        rcases Finset.mem_image.mp he with ⟨J, hJ, rfl⟩
        have hJsub := subset_Icc_one_of_mem_omegaSet hIsub hJ
        have hJcard := card_of_mem_omegaSet hIcard hJ
        have h0not : (0 : Fin (n + 1)) ∉ J.image (fun j ↦ Fin.ofNat (n + 1) j) := by
          rw [Finset.mem_image]
          rintro ⟨j, hj, hjEq⟩
          have hjIcc := Finset.mem_Icc.mp (hJsub hj)
          have hval : (Fin.ofNat (n + 1) j).val = j := Nat.mod_eq_of_lt (by omega)
          have h0 : (Fin.ofNat (n + 1) j).val = 0 := congrArg Fin.val hjEq
          omega
        have hinj : Set.InjOn (fun j ↦ Fin.ofNat (n + 1) j) (J : Set ℕ) := by
          intro j₁ hj₁ j₂ hj₂ hEq
          have h1 := Finset.mem_Icc.mp (hJsub hj₁)
          have h2 := Finset.mem_Icc.mp (hJsub hj₂)
          have hv1 : (Fin.ofNat (n + 1) j₁).val = j₁ := Nat.mod_eq_of_lt (by omega)
          have hv2 : (Fin.ofNat (n + 1) j₂).val = j₂ := Nat.mod_eq_of_lt (by omega)
          calc
            j₁ = (Fin.ofNat (n + 1) j₁).val := hv1.symm
            _ = (Fin.ofNat (n + 1) j₂).val := congrArg Fin.val hEq
            _ = j₂ := hv2
        rw [Finset.card_insert_of_notMem h0not, Finset.card_image_of_injOn hinj, hJcard]
        omega }

theorem canonicalMinFFamily_mem_FFamily {k n : ℕ} {I : Finset ℕ}
    (hk : 1 ≤ k) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1)) :
    canonicalMinFFamily hk hI ∈ FFamily.{0} k n I := by
  rw [mem_FFamily_iff]
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      (Finset.Iic n).image (fun i ↦ Fin.ofNat (n + 1) i) ∪
        (omegaSet k n I).image (fun _ ↦ (0 : Fin (n + 1))) := by
    ext v
    simp only [Finset.mem_univ, true_iff, Finset.mem_union, Finset.mem_image, Finset.mem_Iic]
    left
    refine ⟨v.val, Nat.le_of_lt_succ v.isLt, ?_⟩
    ext
    exact Nat.mod_eq_of_lt v.isLt
  refine ⟨fun i ↦ Fin.ofNat (n + 1) i, fun _ ↦ (0 : Fin (n + 1)), ?_, rfl, ?_, huniv, rfl⟩
  · intro i j hij hjn
    change Fin.ofNat (n + 1) i < Fin.ofNat (n + 1) j
    rw [Fin.lt_def]
    have hi : (Fin.ofNat (n + 1) i).val = i := Nat.mod_eq_of_lt (by omega)
    have hj : (Fin.ofNat (n + 1) j).val = j := Nat.mod_eq_of_lt (by omega)
    omega
  · intro _ _
    exact ⟨Fin.zero_le _, Fin.zero_le _⟩

/-- Any monochromatic clique of size at least $n + 1$ in a $k$-edge coloring `c` of a linearly
ordered vertex set `W` contains both a monochromatic ordered copy of a member of
$\mathcal{F}_I^{(k)}(n)$ and a monochromatic ordered copy of a member of
$\mathrm{rev}\,\mathcal{F}_I^{(k)}(n)$ in that same color. -/
theorem exists_monoOrdCopy_FFamily_and_revFFamily_of_isUniformMono {k n : ℕ} {I : Finset ℕ}
    {W κ : Type*} [LinearOrder W] {c : {e : Finset W // #e = k} → κ} {α : κ} {S : Finset W}
    (hk : 1 ≤ k) (hI : I ∈ (Finset.Icc 1 n).powersetCard (k - 1))
    (hScard : n + 1 ≤ #S) (hmono : Finset.IsUniformMono k c α S) :
    (∃ F₁ ∈ FFamily.{0} k n I, ContainsMonoOrdCopy F₁ c α) ∧
    (∃ F₂ ∈ revFFamily.{0} k n I, ContainsMonoOrdCopy F₂ c α) := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hScard
  have hTmono : Finset.IsUniformMono k c α T := hmono.subset hTS
  let embT : Fin (n + 1) ↪o W :=
    (T.orderIsoOfFin hTcard).toOrderEmbedding.trans (OrderEmbedding.subtype (· ∈ T))
  let F₀ := canonicalMinFFamily hk hI
  have hF₀ : F₀ ∈ FFamily.{0} k n I := canonicalMinFFamily_mem_FFamily hk hI
  have hcopy₁ : ContainsMonoOrdCopy F₀ c α := by
    refine ⟨embT, fun e he ↦ ?_⟩
    apply Finset.isUniformMono_iff.mp hTmono (e.map embT.toEmbedding)
      ((Finset.card_map _).trans (F₀.edge_card e he))
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨v, _, rfl⟩
    exact (T.orderIsoOfFin hTcard v).2
  have hcopy₂ : ContainsMonoOrdCopy F₀.rev c α := by
    let embRev : F₀.rev.V ↪o W := Fin.revOrderIso.toOrderEmbedding.trans embT
    refine ⟨embRev, fun e he ↦ ?_⟩
    apply Finset.isUniformMono_iff.mp hTmono (e.map embRev.toEmbedding)
      ((Finset.card_map _).trans (F₀.rev.edge_card e he))
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨v, _, rfl⟩
    exact (T.orderIsoOfFin hTcard (Fin.revOrderIso v)).2
  exact ⟨⟨F₀, hF₀, hcopy₁⟩, ⟨F₀.rev, rev_mem_revFFamily_of_mem_FFamily hF₀, hcopy₂⟩⟩

end Papers.arxiv_2603_06799
