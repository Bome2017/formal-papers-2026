module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gang Chen, Wenhua Zhao, "An affirmative
   answer to a question on connectivity of p-subgroup posets with irreducible characters",
   arXiv:2602.13354v1, https://arxiv.org/abs/2602.13354. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Nilpotent.CentralSeries
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.GroupTheory.PGroup
public import Papers.arxiv_2602_13354.CharacterBridge
public import Papers.arxiv_2602_13354.MackeyAndCenter
import Mathlib.GroupTheory.Sylow

/-!
# The Poset $\Gamma_{p,e}(G)$ of $p$-Subgroups with Irreducible Characters

This module defines the poset $\Gamma_{p,e}(G)$ studied in `arXiv:2602.13354v1` and `[MY]` and
establishes its order structure, comparability graph, connected components $\pi_0(\Gamma_{p,e}(G))$,
monotone-surjection bound, abelian component count, and intersection subgroup $I$:

* `subgroupsAbove p e G`: the family $\mathcal{S}_{p,e}(G)$ of $p$-subgroups $H \le G$ with
  $|H| > p^e$.
* `SubgroupCharPoset p e G`: the poset $\Gamma_{p,e}(G) = \{(H, \varphi) \mid H \in
  \mathcal{S}_{p,e}(G),\ \varphi \in \mathrm{Irr}(H)\}$ with partial order
  $(K, \psi) \le (H, \varphi) \iff K \le H \text{ and } [\varphi_K, \psi] \ne 0$.
* `comparabilityGraph`, `ConnectedInPoset`, `piZero`, `piZeroMk`, and `PosetIsConnected`:
  connectivity and connected components $\pi_0(\Gamma_{p,e}(G))$.
* `card_piZero_le_of_surjective_monotone`: Meng–Yang Lemma 5 (`|\pi_0(\Gamma_2)| \le
  |\pi_0(\Gamma_1)|` for a surjective monotone map $\Gamma_1 \twoheadrightarrow \Gamma_2$).
* `card_piZero_of_isMulCommutative_of_card_eq_pow_succ`: for a finite abelian $p$-group $A$ of
  order $p^{f+1}$, $|\pi_0(\Gamma_{p,f}(A))| = |A|$.
* `intersectionOrderSucc p e G`: the intersection $I$ of all subgroups of order $p^{e+1}$ in $G$,
  its normality in $G$, its containment in every $H \in \mathcal{S}_{p,e}(G)$, finite tuple
  representation, and triviality criterion $I = 1 \iff I \cap Z(G) = 1$ in a finite $p$-group.

## Source correspondence

* Definitions of $\mathcal{S}_{p,e}(G)$, $\Gamma_{p,e}(G)$, $\pi_0(\Gamma_{p,e}(G))$, $I$, and
  `\cite[Lemma 5]{MY}` in `An_affirmative_answer.tex`
  (Section 1, lines 225–244; Section 2, Theorem 2.3 `\label{2113c}`).
-/

public section

namespace Papers.arxiv_2602_13354

open TauCeti

universe u v

section SubgroupsAbove

/-- The set $\mathcal{S}_{p,e}(G)$ of all $p$-subgroups $H \le G$ whose order exceeds $p^e$. -/
def subgroupsAbove (p e : ℕ) (G : Type u) [Group G] : Set (Subgroup G) :=
  {H : Subgroup G | IsPGroup p H ∧ p ^ e < Nat.card H}

/-- Membership characterization for `subgroupsAbove`. -/
@[simp]
theorem mem_subgroupsAbove_iff {p e : ℕ} {G : Type u} [Group G] {H : Subgroup G} :
    H ∈ subgroupsAbove p e G ↔ IsPGroup p H ∧ p ^ e < Nat.card H :=
  Iff.rfl

/-- Every subgroup in `subgroupsAbove p e G` has positive finite cardinality. -/
theorem card_pos_of_mem_subgroupsAbove {p e : ℕ} {G : Type u} [Group G] {H : Subgroup G}
    (hH : H ∈ subgroupsAbove p e G) : 0 < Nat.card H :=
  lt_of_le_of_lt (Nat.zero_le _) hH.2

/-- Every subgroup in `subgroupsAbove p e G` is finite. -/
theorem finite_of_mem_subgroupsAbove {p e : ℕ} {G : Type u} [Group G] {H : Subgroup G}
    (hH : H ∈ subgroupsAbove p e G) : Finite H :=
  Nat.finite_of_card_ne_zero (card_pos_of_mem_subgroupsAbove hH).ne'

/-- If `p` is prime and `H ∈ subgroupsAbove p e G`, then `p ^ (e + 1) ≤ Nat.card H`. -/
theorem pow_succ_le_card_of_mem_subgroupsAbove {p e : ℕ} {G : Type u} [Group G] {H : Subgroup G}
    (hp : p.Prime) (hH : H ∈ subgroupsAbove p e G) : p ^ (e + 1) ≤ Nat.card H := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite H := finite_of_mem_subgroupsAbove hH
  obtain ⟨k, hk⟩ := hH.1.exists_card_eq
  rw [hk]
  have hlt : p ^ e < p ^ k := hk ▸ hH.2
  have hek : e < k := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
  exact Nat.pow_le_pow_right hp.pos hek

/-- If `p` is prime and `H ∈ subgroupsAbove p e G`, then `H` contains a subgroup `H₀ ≤ H` of
order `p ^ (e + 1)`. -/
theorem exists_subgroup_card_pow_succ_le_of_mem_subgroupsAbove {p e : ℕ} {G : Type u} [Group G]
    {H : Subgroup G} (hp : p.Prime) (hH : H ∈ subgroupsAbove p e G) :
    ∃ H₀ : Subgroup G, Nat.card H₀ = p ^ (e + 1) ∧ H₀ ≤ H := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Finite H := finite_of_mem_subgroupsAbove hH
  obtain ⟨k, hk⟩ := hH.1.exists_card_eq
  have hle : p ^ (e + 1) ≤ Nat.card H := pow_succ_le_card_of_mem_subgroupsAbove hp hH
  rw [hk] at hle
  have hek : e + 1 ≤ k := (Nat.pow_le_pow_iff_right hp.one_lt).mp hle
  have hdvd : p ^ (e + 1) ∣ Nat.card H := by
    rw [hk]
    exact Nat.pow_dvd_pow p hek
  exact Sylow.exists_subgroup_card_pow_prime_le hp H hdvd

end SubgroupsAbove

section PosetDefinition

/-- Elements of the poset $\Gamma_{p,e}(G)$: pairs `(H, φ)` with $H \in \mathcal{S}_{p,e}(G)$
and $\varphi \in \mathrm{Irr}(H)$. -/
@[ext]
structure SubgroupCharPoset (p e : ℕ) (G : Type u) [Group G] where
  /-- The underlying $p$-subgroup of order exceeding $p^e$. -/
  subgroup : Subgroup G
  /-- The complex irreducible character on `subgroup`. -/
  char : ↥subgroup → ℂ
  /-- Proof that `subgroup` belongs to $\mathcal{S}_{p,e}(G)$. -/
  mem_subgroupsAbove : subgroup ∈ subgroupsAbove p e G
  /-- Proof that `char` belongs to $\mathrm{Irr}(\text{subgroup})$. -/
  mem_irr : char ∈ TauCeti.irreducibleCharacters ℂ ↥subgroup

/-- `SubgroupCharPoset p e G` is finite whenever `G` is finite. -/
instance instFiniteSubgroupCharPoset {p e : ℕ} {G : Type u} [Group G] [Finite G] :
    Finite (SubgroupCharPoset p e G) := by
  let emb : SubgroupCharPoset p e G → (H : Subgroup G) × TauCeti.irreducibleCharacters ℂ ↥H :=
    fun x ↦ ⟨x.subgroup, ⟨x.char, x.mem_irr⟩⟩
  have hinj : Function.Injective emb := by
    intro x y hxy
    have hsub : x.subgroup = y.subgroup := congrArg Sigma.fst hxy
    rcases x with ⟨Hx, φx, hx1, hx2⟩
    rcases y with ⟨Hy, φy, hy1, hy2⟩
    dsimp only [emb] at hxy
    subst hsub
    have hval : (⟨φx, hx2⟩ : TauCeti.irreducibleCharacters ℂ ↥Hx) = ⟨φy, hy2⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp hxy).2
    have hφ : φx = φy := congrArg Subtype.val hval
    subst hφ
    rfl
  have _ : ∀ H : Subgroup G, Finite (TauCeti.irreducibleCharacters ℂ ↥H) := fun H ↦
    Finite.of_equiv _ (TauCeti.finEquivIrreducibleCharacters (k := ℂ) (G := ↥H))
  exact Finite.of_injective emb hinj

section OrderStructure

variable {p e : ℕ} {G : Type u} [Group G] [Finite G]

/-- Partial order on $\Gamma_{p,e}(G)$:
`(K, ψ) ≤ (H, φ) ↔ K ≤ H ∧ [φ_K, ψ] ≠ 0`. -/
noncomputable instance instPartialOrderSubgroupCharPoset :
    PartialOrder (SubgroupCharPoset p e G) where
  le x y := ∃ h : x.subgroup ≤ y.subgroup,
    charInner (y.char ∘ Subgroup.inclusion h) x.char ≠ 0
  le_refl x := by
    refine ⟨le_rfl, ?_⟩
    have hid : x.char ∘ Subgroup.inclusion (le_rfl : x.subgroup ≤ x.subgroup) = x.char := rfl
    rw [hid, charInner_irr_self x.mem_irr]
    exact one_ne_zero
  le_trans x y z hxy hyz := by
    obtain ⟨h1, hc1⟩ := hxy
    obtain ⟨h2, hc2⟩ := hyz
    exact ⟨h1.trans h2, charInner_res_trans_ne_zero h1 h2 z.mem_irr y.mem_irr x.mem_irr hc2 hc1⟩
  le_antisymm x y hxy hyx := by
    obtain ⟨h1, hc1⟩ := hxy
    obtain ⟨h2, _⟩ := hyx
    have hsub : x.subgroup = y.subgroup := le_antisymm h1 h2
    rcases x with ⟨Hx, φx, hx1, hx2⟩
    rcases y with ⟨Hy, φy, hy1, hy2⟩
    dsimp only at hsub h1 hc1
    subst hsub
    have hid : φy ∘ Subgroup.inclusion h1 = φy := rfl
    rw [hid, charInner_irr_ne_zero_iff hy2 hx2] at hc1
    subst hc1
    rfl

/-- Characterization of the partial order on `SubgroupCharPoset p e G`. -/
@[simp]
theorem subgroupCharPoset_le_iff {x y : SubgroupCharPoset p e G} :
    x ≤ y ↔ ∃ h : x.subgroup ≤ y.subgroup,
      charInner (y.char ∘ Subgroup.inclusion h) x.char ≠ 0 :=
  Iff.rfl

/-- Characterization of equality of underlying subgroups when `x ≤ y` in `SubgroupCharPoset`. -/
theorem eq_of_le_of_subgroup_eq {x y : SubgroupCharPoset p e G} (hle : x ≤ y)
    (hsub : x.subgroup = y.subgroup) : x = y := by
  obtain ⟨h1, hc1⟩ := hle
  rcases x with ⟨Hx, φx, hx1, hx2⟩
  rcases y with ⟨Hy, φy, hy1, hy2⟩
  dsimp only at hsub h1 hc1
  subst hsub
  have hid : φy ∘ Subgroup.inclusion h1 = φy := rfl
  rw [hid, charInner_irr_ne_zero_iff hy2 hx2] at hc1
  subst hc1
  rfl

end OrderStructure

end PosetDefinition

section ConnectivityAndPiZero

variable (p e : ℕ) (G : Type u) [Group G] [Finite G]

/-- The comparability simple graph of $\Gamma_{p,e}(G)$, joining distinct comparable pairs. -/
def comparabilityGraph : SimpleGraph (SubgroupCharPoset p e G) :=
  SimpleGraph.fromRel (fun x y ↦ x ≤ y ∨ y ≤ x)

/-- Adjacency in `comparabilityGraph p e G`. -/
@[simp]
theorem comparabilityGraph_adj {x y : SubgroupCharPoset p e G} :
    (comparabilityGraph p e G).Adj x y ↔ x ≠ y ∧ (x ≤ y ∨ y ≤ x) := by
  rw [comparabilityGraph, SimpleGraph.fromRel_adj]
  tauto

/-- The set $\pi_0(\Gamma_{p,e}(G))$ of connected components of $\Gamma_{p,e}(G)$. -/
def piZero : Type u :=
  (comparabilityGraph p e G).ConnectedComponent

/-- $\Gamma_{p,e}(G)$ is connected iff its comparability graph is connected (nonempty and
single-component). -/
def PosetIsConnected : Prop :=
  (comparabilityGraph p e G).Connected

variable {p e G}

/-- Two pairs in $\Gamma_{p,e}(G)$ are connected if they are reachable in `comparabilityGraph`. -/
def ConnectedInPoset (x y : SubgroupCharPoset p e G) : Prop :=
  (comparabilityGraph p e G).Reachable x y

/-- The connected component `[(H, φ)] ∈ π₀(Γ_{p,e}(G))` containing `x`. -/
def piZeroMk (x : SubgroupCharPoset p e G) : piZero p e G :=
  (comparabilityGraph p e G).connectedComponentMk x

/-- `piZero p e G` is finite whenever `G` is finite. -/
instance instFinitePiZero : Finite (piZero p e G) :=
  Finite.of_surjective (piZeroMk (p := p) (e := e) (G := G)) Quot.mk_surjective

/-- `piZeroMk x = piZeroMk y` iff `ConnectedInPoset x y`. -/
@[simp]
theorem piZeroMk_eq_iff {x y : SubgroupCharPoset p e G} :
    piZeroMk x = piZeroMk y ↔ ConnectedInPoset x y :=
  SimpleGraph.ConnectedComponent.eq

/-- `piZeroMk` is surjective onto `piZero p e G`. -/
theorem piZeroMk_surjective :
    Function.Surjective (piZeroMk (p := p) (e := e) (G := G)) :=
  Quot.mk_surjective

/-- Reflexivity of `ConnectedInPoset`. -/
theorem ConnectedInPoset.refl (x : SubgroupCharPoset p e G) : ConnectedInPoset x x :=
  SimpleGraph.Reachable.refl x

/-- Symmetry of `ConnectedInPoset`. -/
theorem ConnectedInPoset.symm {x y : SubgroupCharPoset p e G} (h : ConnectedInPoset x y) :
    ConnectedInPoset y x :=
  SimpleGraph.Reachable.symm h

/-- Transitivity of `ConnectedInPoset`. -/
theorem ConnectedInPoset.trans {x y z : SubgroupCharPoset p e G}
    (h1 : ConnectedInPoset x y) (h2 : ConnectedInPoset y z) :
    ConnectedInPoset x z :=
  SimpleGraph.Reachable.trans h1 h2

/-- If `x ≤ y` in $\Gamma_{p,e}(G)$, then `x` and `y` are connected. -/
theorem connectedInPoset_of_le {x y : SubgroupCharPoset p e G} (h : x ≤ y) :
    ConnectedInPoset x y := by
  by_cases hxy : x = y
  · subst hxy
    exact ConnectedInPoset.refl x
  · exact SimpleGraph.Adj.reachable ((comparabilityGraph_adj p e G).mpr ⟨hxy, Or.inl h⟩)

/-- If `y ≤ x` in $\Gamma_{p,e}(G)$, then `x` and `y` are connected. -/
theorem connectedInPoset_of_ge {x y : SubgroupCharPoset p e G} (h : y ≤ x) :
    ConnectedInPoset x y :=
  (connectedInPoset_of_le h).symm

/-- If every edge in `comparabilityGraph p e G` connects only identical elements, then
`ConnectedInPoset x y` implies `x = y`. -/
theorem eq_of_connectedInPoset_of_adj_eq
    (hadj_eq : ∀ x y : SubgroupCharPoset p e G, (comparabilityGraph p e G).Adj x y → x = y)
    {x y : SubgroupCharPoset p e G} (h : ConnectedInPoset x y) : x = y := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hadj_eq _ _ hadj).trans ih

/-- Characterization of `PosetIsConnected p e G` by `Nat.card (piZero p e G) = 1`. -/
theorem posetIsConnected_iff_card_piZero_eq_one :
    PosetIsConnected p e G ↔ Nat.card (piZero p e G) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨fun hc ↦ ?_, fun ⟨hsub, hne⟩ ↦ ?_⟩
  · refine ⟨⟨fun c₁ c₂ ↦ ?_⟩, ⟨piZeroMk hc.nonempty.some⟩⟩
    obtain ⟨x, rfl⟩ := piZeroMk_surjective c₁
    obtain ⟨y, rfl⟩ := piZeroMk_surjective c₂
    exact piZeroMk_eq_iff.mpr (hc.preconnected x y)
  · have _ : Nonempty (SubgroupCharPoset p e G) := ⟨hne.some.out⟩
    refine ⟨fun x y ↦ ?_⟩
    exact piZeroMk_eq_iff.mp (hsub.elim (piZeroMk x) (piZeroMk y))

/-- **Meng–Yang Lemma 5 (`\cite[Lemma 5]{MY}`)**: any surjective monotone map
$f : \Gamma_{p_1,e_1}(G_1) \twoheadrightarrow \Gamma_{p_2,e_2}(G_2)$ induces a surjection on
connected components, hence $|\pi_0(\Gamma_{p_2,e_2}(G_2))| \le |\pi_0(\Gamma_{p_1,e_1}(G_1))|$. -/
theorem card_piZero_le_of_surjective_monotone
    {p₁ e₁ p₂ e₂ : ℕ} {G₁ : Type u} {G₂ : Type v}
    [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (f : SubgroupCharPoset p₁ e₁ G₁ → SubgroupCharPoset p₂ e₂ G₂)
    (hmono : Monotone f) (hsurj : Function.Surjective f) :
    Nat.card (piZero p₂ e₂ G₂) ≤ Nat.card (piZero p₁ e₁ G₁) := by
  have hadj : ∀ x y : SubgroupCharPoset p₁ e₁ G₁,
      (comparabilityGraph p₁ e₁ G₁).Adj x y →
        (comparabilityGraph p₂ e₂ G₂).Reachable (f x) (f y) := by
    intro x y hxy
    rcases ((comparabilityGraph_adj p₁ e₁ G₁).mp hxy).2 with hle | hge
    · exact connectedInPoset_of_le (hmono hle)
    · exact connectedInPoset_of_ge (hmono hge)
  have hreach : ∀ x y : SubgroupCharPoset p₁ e₁ G₁,
      ConnectedInPoset x y → ConnectedInPoset (f x) (f y) := by
    intro x y hxy
    obtain ⟨w⟩ := hxy
    induction w with
    | nil => exact ConnectedInPoset.refl _
    | cons hadj_step _ ih => exact (hadj _ _ hadj_step).trans ih
  let g : piZero p₁ e₁ G₁ → piZero p₂ e₂ G₂ :=
    SimpleGraph.ConnectedComponent.lift (fun x ↦ piZeroMk (f x)) fun x y hxy _ ↦
      piZeroMk_eq_iff.mpr (hreach x y ⟨hxy⟩)
  have hg_surj : Function.Surjective g := by
    intro c₂
    obtain ⟨y, rfl⟩ := piZeroMk_surjective c₂
    obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨piZeroMk x, rfl⟩
  exact Nat.card_le_card_of_surjective g hg_surj

/-- For a finite abelian $p$-group $A$ of order $p^{f+1}$, $|\pi_0(\Gamma_{p,f}(A))| = |A|$. -/
theorem card_piZero_of_isMulCommutative_of_card_eq_pow_succ
    {A : Type u} [Group A] [Finite A] [IsMulCommutative A]
    {p f : ℕ} (hp : p.Prime) (hA : Nat.card A = p ^ (f + 1)) :
    Nat.card (piZero p f A) = Nat.card A := by
  have hpg : IsPGroup p A := IsPGroup.of_card hA
  have htop_mem : (⊤ : Subgroup A) ∈ subgroupsAbove p f A := by
    refine ⟨hpg.to_subgroup ⊤, ?_⟩
    rw [Subgroup.card_top, hA]
    exact Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self f)
  have hsub_eq_top : ∀ x : SubgroupCharPoset p f A, x.subgroup = ⊤ := by
    intro x
    have hle1 : p ^ (f + 1) ≤ Nat.card x.subgroup :=
      pow_succ_le_card_of_mem_subgroupsAbove hp x.mem_subgroupsAbove
    have hle2 : Nat.card x.subgroup ≤ Nat.card A :=
      Nat.le_of_dvd Nat.card_pos (Subgroup.card_subgroup_dvd_card x.subgroup)
    rw [hA] at hle2
    exact Subgroup.eq_top_of_card_eq x.subgroup ((le_antisymm hle2 hle1).trans hA.symm)
  let eqvTop (H : Subgroup A) (hH : H = ⊤) : ↥(⊤ : Subgroup A) ≃* ↥H :=
    { toFun := fun y ↦ ⟨y.1, hH ▸ y.2⟩
      invFun := fun y ↦ ⟨y.1, trivial⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let e₁ : TauCeti.irreducibleCharacters ℂ ↥(⊤ : Subgroup A) ≃ SubgroupCharPoset p f A :=
    { toFun := fun φ ↦ ⟨⊤, φ.1, htop_mem, φ.2⟩
      invFun := fun x ↦ ⟨x.char ∘ eqvTop x.subgroup (hsub_eq_top x),
        comp_mem_irr_of_mulEquiv (eqvTop x.subgroup (hsub_eq_top x)) x.mem_irr⟩
      left_inv := fun φ ↦ by
        ext g
        rfl
      right_inv := fun x ↦ by
        rcases x with ⟨H, φ, h1, h2⟩
        have hH : H = ⊤ := hsub_eq_top ⟨H, φ, h1, h2⟩
        dsimp only
        subst hH
        rfl }
  have hle_eq : ∀ x y : SubgroupCharPoset p f A, x ≤ y → x = y := by
    intro x y hle
    exact eq_of_le_of_subgroup_eq hle ((hsub_eq_top x).trans (hsub_eq_top y).symm)
  have hbot : comparabilityGraph p f A = ⊥ := by
    ext x y
    simp only [comparabilityGraph_adj, SimpleGraph.bot_adj, iff_false, not_and]
    intro hne hcomp
    rcases hcomp with hle | hge
    · exact hne (hle_eq x y hle)
    · exact hne (hle_eq y x hge).symm
  have hpi_equiv : SubgroupCharPoset p f A ≃ piZero p f A :=
    { toFun := piZeroMk
      invFun := SimpleGraph.ConnectedComponent.lift id fun x y hxy _ ↦ by
        cases hxy with
        | nil => rfl
        | @cons _ u _ hadj _ =>
            rw [hbot] at hadj
            exact False.elim hadj
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by
        obtain ⟨x, rfl⟩ := piZeroMk_surjective c
        rfl }
  calc Nat.card (piZero p f A)
      = Nat.card (SubgroupCharPoset p f A) := (Nat.card_congr hpi_equiv).symm
    _ = Nat.card (TauCeti.irreducibleCharacters ℂ ↥(⊤ : Subgroup A)) :=
        (Nat.card_congr e₁).symm
    _ = Nat.card ↥(⊤ : Subgroup A) :=
        card_irreducibleCharacters_eq_card_of_isMulCommutative
    _ = Nat.card A := Nat.card_congr Subgroup.topEquiv.toEquiv

end ConnectivityAndPiZero

section IntersectionOrderSucc

/-- The intersection $I$ of all subgroups of order $p^{e+1}$ in $G$. -/
def intersectionOrderSucc (p e : ℕ) (G : Type u) [Group G] : Subgroup G :=
  ⨅ (H : Subgroup G) (_ : Nat.card H = p ^ (e + 1)), H

/-- Membership characterization for `intersectionOrderSucc p e G`. -/
@[simp]
theorem mem_intersectionOrderSucc_iff {p e : ℕ} {G : Type u} [Group G] {g : G} :
    g ∈ intersectionOrderSucc p e G ↔
      ∀ H : Subgroup G, Nat.card H = p ^ (e + 1) → g ∈ H := by
  unfold intersectionOrderSucc
  simp only [Subgroup.mem_iInf]

/-- `intersectionOrderSucc p e G` is a normal subgroup of `G`. -/
instance instNormalIntersectionOrderSucc {p e : ℕ} {G : Type u} [Group G] :
    (intersectionOrderSucc p e G).Normal := by
  refine ⟨fun g hg x ↦ ?_⟩
  rw [mem_intersectionOrderSucc_iff] at hg ⊢
  intro H hH
  let H' : Subgroup G := H.map (MulAut.conj x⁻¹).toMonoidHom
  have hH' : Nat.card H' = p ^ (e + 1) := by
    have hcard : Nat.card H = Nat.card H' :=
      Nat.card_congr (H.equivMapOfInjective (MulAut.conj x⁻¹).toMonoidHom
        (MulAut.conj x⁻¹).injective).toEquiv
    exact hcard.symm.trans hH
  obtain ⟨y, hyH, hy_eq⟩ := Subgroup.mem_map.mp (hg H' hH')
  have hgx : x * g * x⁻¹ = y := by
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hy_eq
    rw [← hy_eq]
    group
  rwa [hgx]

/-- In any group, `intersectionOrderSucc p e G ≤ H` for every $H \in \mathcal{S}_{p,e}(G)$
when `p` is prime. -/
theorem intersectionOrderSucc_le_of_mem_subgroupsAbove {p e : ℕ} {G : Type u} [Group G]
    (hp : p.Prime) {H : Subgroup G} (hH : H ∈ subgroupsAbove p e G) :
    intersectionOrderSucc p e G ≤ H := by
  obtain ⟨H₀, hH₀_card, hH₀_le⟩ :=
    exists_subgroup_card_pow_succ_le_of_mem_subgroupsAbove hp hH
  intro g hg
  exact hH₀_le ((mem_intersectionOrderSucc_iff.mp hg) H₀ hH₀_card)

/-- When `G` is finite and `p ^ (e + 1) ∣ Nat.card G`, there exist `n : ℕ` and a family
`L : Fin (n + 2) → Subgroup G` of subgroups of order `p ^ (e + 1)` whose intersection equals
`intersectionOrderSucc p e G`. -/
theorem exists_tuple_iInf_eq_intersectionOrderSucc {p e : ℕ} {G : Type u} [Group G] [Finite G]
    (hp : p.Prime) (hdvd : p ^ (e + 1) ∣ Nat.card G) :
    ∃ (n : ℕ) (L : Fin (n + 2) → Subgroup G),
      (∀ j : Fin (n + 2), Nat.card (L j) = p ^ (e + 1)) ∧
        (⨅ j : Fin (n + 2), L j) = intersectionOrderSucc p e G := by
  have _ : Fact p.Prime := ⟨hp⟩
  let _ : Fintype G := Fintype.ofFinite G
  let S : Finset (Subgroup G) :=
    Finset.univ.filter fun H : Subgroup G ↦ Nat.card H = p ^ (e + 1)
  obtain ⟨H₀, hH₀⟩ := Sylow.exists_subgroup_card_pow_prime p (n := e + 1) hdvd
  have hH₀_mem : H₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H₀, hH₀⟩
  let eqv : S ≃ Fin S.card := S.equivFin
  let L : Fin (S.card + 2) → Subgroup G := fun j ↦
    if hj : j.1 < S.card then (eqv.symm ⟨j.1, hj⟩).1 else H₀
  refine ⟨S.card, L, fun j ↦ ?_, ?_⟩
  · dsimp only [L]
    split_ifs with hj
    · exact (Finset.mem_filter.mp (eqv.symm ⟨j.1, hj⟩).2).2
    · exact hH₀
  · ext g
    simp only [Subgroup.mem_iInf, mem_intersectionOrderSucc_iff]
    refine ⟨fun hg H hH ↦ ?_, fun hg j ↦ ?_⟩
    · have hH_mem : H ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ H, hH⟩
      let idx := eqv ⟨H, hH_mem⟩
      have hidx_lt : idx.1 < S.card := idx.2
      have hL : L ⟨idx.1, Nat.lt_add_right 2 hidx_lt⟩ = H := by
        have h1 : L ⟨idx.1, Nat.lt_add_right 2 hidx_lt⟩ = (eqv.symm idx).1 := by
          dsimp only [L]
          split_ifs
          rfl
        exact h1.trans (congrArg Subtype.val (eqv.symm_apply_apply ⟨H, hH_mem⟩))
      rw [← hL]
      exact hg ⟨idx.1, Nat.lt_add_right 2 hidx_lt⟩
    · dsimp only [L]
      split_ifs with hj
      · exact hg _ (Finset.mem_filter.mp (eqv.symm ⟨j.1, hj⟩).2).2
      · exact hg H₀ hH₀

/-- In a finite $p$-group `G`, `intersectionOrderSucc p e G = ⊥` if and only if
`intersectionOrderSucc p e G ⊓ Subgroup.center G = ⊥`. -/
theorem intersectionOrderSucc_eq_bot_iff_inf_center_eq_bot {p e : ℕ} {G : Type u}
    [Group G] [Finite G] (hp : p.Prime) (hG : IsPGroup p G) :
    intersectionOrderSucc p e G = ⊥ ↔
      intersectionOrderSucc p e G ⊓ Subgroup.center G = ⊥ := by
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : Group.IsNilpotent G := hG.isNilpotent
  exact Subgroup.inf_center_eq_bot_iff.symm

end IntersectionOrderSucc

end Papers.arxiv_2602_13354
