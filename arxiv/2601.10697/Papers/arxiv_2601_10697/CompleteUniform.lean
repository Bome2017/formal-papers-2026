module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuj Mukherjee, Sagnik Chatterjee, Alhad
   Sethi, "Perfect Secret Key Generation for a class of Hypergraphical Sources",
   arXiv:2601.10697 (v3), https://arxiv.org/abs/2601.10697. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_10697.HamiltonianPacking
public import Papers.arxiv_2601_10697.Multiterminal

/-!
# Perfect Secret Keys Achieving Capacity for Complete $t$-Uniform Hypergraphs

This module formalizes Section III and Appendix B of Manuj Mukherjee, Sagnik Chatterjee, and Alhad
Sethi, *"Perfect Secret Key Generation for a Class of Hypergraphical Sources"*
(`arXiv:2601.10697v3`).

## Main declarations

* `star_singletonInfo_choose_identity`, `complete_uniform_rate_choose_identity`: binomial rate
  identities for star hypergraphs $S_i = S_{K_{m,t}, i}$ (line 282) and complete $t$-uniform
  hypergraphs $K_{m,t}$ (Equation (4), line 295).
* `LinearCommScheme.comapEquiv`, `LinearCommScheme.achievesPerfectOmniscience_comapEquiv`:
  transport of blocklength-1 linear communication schemes and perfect omniscience along
  vertex-preserving edge bijections.
* `starLinearCommScheme`, `achievesPerfectOmniscience_starLinearCommScheme`, `lemma_potstar`,
  `isTypeSHypergraph_completeStarEdges`, `hypergraphSKCapacity_completeStarEdges`: Lemma 5
  (`lem:potstar`, lines 267–284) — explicit linear communication scheme of
  $\binom{m-1}{t-1} - \binom{m-2}{t-2}$ bits on $S_i$ achieving perfect omniscience and generating
  a capacity-achieving blocklength-1 perfect secret key of rate $\binom{m-2}{t-2}$.
* `starPieceLinearCommScheme`, `achievesPerfectOmniscience_starPieceLinearCommScheme`,
  `lemma_decomposition_star_packing`: Lemma 4 (`lemma:decomposition`, Section III line 256 &
  Appendix B lines 427–432) — blocklength-$t$ star decomposition of $K_{m,t}$ into $m$ disjoint
  star pieces $\mathcal{E}_{(l)}$, each equipped with an explicit linear perfect-omniscience
  scheme and a blocklength-1 perfect secret key protocol of $\binom{m-2}{t-2}$ bits.
* `lemma_typescomp`, `isTypeSHypergraph_completeUniformEdges`,
  `hypergraphSKCapacity_completeUniformEdges`: Lemma 3 (`lem:typescomp`, line 232) — $K_{m,t}$ is
  Type-$\mathcal{S}$ with secret key capacity $\frac{t-1}{m-1}\binom{m}{t}$.
* `completeUniformPerfectSKProtocol`, `theorem_kmt`: Theorem 6 (`thm:kmt`, lines 288–298) —
  explicit blocklength-$t$ perfect secret key generation protocol for $K_{m,t}$ achieving secret
  key capacity $\frac{t-1}{m-1}\binom{m}{t}$.

## Source correspondence

* Section III, Lemma 3 (`lem:typescomp`, line 232) $\leftrightarrow$ `lemma_typescomp`,
  `isTypeSHypergraph_completeUniformEdges`, `hypergraphSKCapacity_completeUniformEdges`.
* Section III, Lemma 4 (`lemma:decomposition`, line 256) & Appendix B (lines 427–432)
  $\leftrightarrow$ `lemma_decomposition_star_packing`, `starPieceLinearCommScheme`.
* Section III, Lemma 5 (`lem:potstar`, lines 267–284) $\leftrightarrow$ `starLinearCommScheme`,
  `achievesPerfectOmniscience_starLinearCommScheme`, `lemma_potstar`,
  `isTypeSHypergraph_completeStarEdges`, `hypergraphSKCapacity_completeStarEdges`.
* Section III, Theorem 6 (`thm:kmt`, lines 288–298) & Equation (4) (line 295) $\leftrightarrow$
  `complete_uniform_rate_choose_identity`, `completeUniformPerfectSKProtocol`, `theorem_kmt`.
-/

public section

noncomputable section

namespace Papers.arxiv_2601_10697

open scoped BigOperators
open Finset InformationTheory Matrix

/-! ### 1. Binomial Rate Identities for Star and Complete $t$-Uniform Hypergraphs -/

section BinomialIdentities

/-- Absorption identity $(m - 1) \binom{m - 2}{t - 2} = \binom{m - 1}{t - 1} (t - 1)$ in
$\mathbb{N}$ for $2 \le t$ and $2 \le m$. -/
theorem mul_choose_sub_two_eq {m t : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ m) :
    (m - 1) * (m - 2).choose (t - 2) = (m - 1).choose (t - 1) * (t - 1) := by
  have hm1 : m - 2 + 1 = m - 1 := by omega
  have ht1 : t - 2 + 1 = t - 1 := by omega
  have h := Nat.add_one_mul_choose_eq (m - 2) (t - 2)
  rwa [hm1, ht1] at h

/-- Absorption identity $m \binom{m - 1}{t - 1} = \binom{m}{t} t$ in $\mathbb{N}$ for $1 \le t$ and
$1 \le m$. -/
theorem mul_choose_sub_one_eq {m t : ℕ} (ht : 1 ≤ t) (hm : 1 ≤ m) :
    m * (m - 1).choose (t - 1) = m.choose t * t := by
  have hm1 : m - 1 + 1 = m := by omega
  have ht1 : t - 1 + 1 = t := by omega
  have h := Nat.add_one_mul_choose_eq (m - 1) (t - 1)
  rwa [hm1, ht1] at h

/-- Binomial inequality $\binom{m - 2}{t - 2} \le \binom{m - 1}{t - 1}$ for $2 \le t$ and
$2 \le m$. -/
theorem choose_sub_two_le_choose_sub_one {m t : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ m) :
    (m - 2).choose (t - 2) ≤ (m - 1).choose (t - 1) := by
  have hm1 : m - 2 + 1 = m - 1 := by omega
  have ht1 : t - 2 + 1 = t - 1 := by omega
  rw [← hm1, ← ht1, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _

/-- **Star Hypergraph Singleton Information Identity (Section III, line 282)**:
For $2 \le t$ and $2 \le m$,
$$\frac{t - 1}{m - 1}\binom{m - 1}{t - 1} = \binom{m - 2}{t - 2}.$$ -/
theorem star_singletonInfo_choose_identity {m t : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ m) :
    ((t : ℝ) - 1) / ((m : ℝ) - 1) * ((m - 1).choose (t - 1) : ℝ) =
      ((m - 2).choose (t - 2) : ℝ) := by
  have hnat := mul_choose_sub_two_eq ht hm
  have hreal : ((m - 1 : ℕ) : ℝ) * ((m - 2).choose (t - 2) : ℝ) =
      ((m - 1).choose (t - 1) : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one] at hreal
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [div_mul_eq_mul_div, div_eq_iff hm_ne]
  linarith

/-- **Equation (4) (Section III, Theorem 6 proof, line 295)**:
For $2 \le t$ and $2 \le m$,
$$\frac{m}{t}\binom{m - 2}{t - 2} = \frac{t - 1}{m - 1}\binom{m}{t}.$$ -/
theorem complete_uniform_rate_choose_identity {m t : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ m) :
    ((m : ℝ) / (t : ℝ)) * ((m - 2).choose (t - 2) : ℝ) =
      ((t : ℝ) - 1) / ((m : ℝ) - 1) * (m.choose t : ℝ) := by
  have hnat := mul_choose_sub_one_eq (by omega : 1 ≤ t) (by omega : 1 ≤ m)
  have hreal : (m : ℝ) * ((m - 1).choose (t - 1) : ℝ) = (m.choose t : ℝ) * (t : ℝ) := by
    exact_mod_cast hnat
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← star_singletonInfo_choose_identity ht hm]
  calc ((m : ℝ) / (t : ℝ)) * (((t : ℝ) - 1) / ((m : ℝ) - 1) * ((m - 1).choose (t - 1) : ℝ))
      = ((t : ℝ) - 1) / ((m : ℝ) - 1) *
          (((m : ℝ) * ((m - 1).choose (t - 1) : ℝ)) / (t : ℝ)) := by ring
    _ = ((t : ℝ) - 1) / ((m : ℝ) - 1) * (((m.choose t : ℝ) * (t : ℝ)) / (t : ℝ)) := by
        rw [hreal]
    _ = ((t : ℝ) - 1) / ((m : ℝ) - 1) * (m.choose t : ℝ) := by
        rw [mul_div_cancel_right₀ _ ht_ne]

end BinomialIdentities

/-! ### 2. Transport of Blocklength-1 Linear Communication Schemes Along Edge Bijections -/

section TransportLinearCommScheme

/-- Canonical equivalence between a finite edge set `E` and its blocklength-1 fictitious copies
`fictitiousCopies E 1`. -/
def finsetEquivFictitiousCopiesOne {α : Type*} (E : Finset α) :
    E ≃ fictitiousCopies E 1 where
  toFun e := ⟨(e.1, 0), mem_fictitiousCopies.mpr e.2⟩
  invFun ej := ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩
  left_inv _ := rfl
  right_inv ej := Subtype.ext (Prod.ext rfl (Subsingleton.elim 0 ej.1.2))

/-- First component of `finsetEquivFictitiousCopiesOne E e`. -/
@[simp, grind =]
theorem finsetEquivFictitiousCopiesOne_apply_fst {α : Type*} (E : Finset α) (e : E) :
    (finsetEquivFictitiousCopiesOne E e).1.1 = e.1 := by rfl

/-- Inverse evaluation of `finsetEquivFictitiousCopiesOne E`. -/
@[simp, grind =]
theorem finsetEquivFictitiousCopiesOne_symm_apply_coe {α : Type*} (E : Finset α)
    (ej : fictitiousCopies E 1) :
    ((finsetEquivFictitiousCopiesOne E).symm ej : α) = ej.1.1 := by rfl

/-- Equivalence on blocklength-1 fictitious copies induced by an equivalence `e : E₂ ≃ E₁`. -/
def fictitiousCopiesEquivOne {α₁ α₂ : Type*} {E₁ : Finset α₁} {E₂ : Finset α₂} (e : E₂ ≃ E₁) :
    fictitiousCopies E₂ 1 ≃ fictitiousCopies E₁ 1 :=
  (finsetEquivFictitiousCopiesOne E₂).symm.trans
    (e.trans (finsetEquivFictitiousCopiesOne E₁))

/-- Definitional unfolding of `fictitiousCopiesEquivOne`. -/
theorem fictitiousCopiesEquivOne_def {α₁ α₂ : Type*} {E₁ : Finset α₁} {E₂ : Finset α₂}
    (e : E₂ ≃ E₁) :
    fictitiousCopiesEquivOne e =
      (finsetEquivFictitiousCopiesOne E₂).symm.trans
        (e.trans (finsetEquivFictitiousCopiesOne E₁)) := by rfl

/-- Underlying edge of `fictitiousCopiesEquivOne e ej`. -/
@[simp, grind =]
theorem fictitiousCopiesEquivOne_apply_fst {α₁ α₂ : Type*} {E₁ : Finset α₁} {E₂ : Finset α₂}
    (e : E₂ ≃ E₁) (ej : fictitiousCopies E₂ 1) :
    (fictitiousCopiesEquivOne e ej).1.1 =
      (e ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩).1 := by rfl

/-- Pullback of a blocklength-1 `LinearCommScheme` along a vertex-preserving equivalence
`e : E₂ ≃ E₁`. -/
@[expose] def LinearCommScheme.comapEquiv {α₁ α₂ M : Type*} {E₁ : Finset α₁}
    {verts₁ : α₁ → Finset M} {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₁ verts₁ 1) (e : E₂ ≃ E₁)
    (hverts : ∀ x : E₂, verts₂ x.1 = verts₁ (e x).1) :
    LinearCommScheme E₂ verts₂ 1 where
  numMsgs := S.numMsgs
  mat i row ej := S.mat i row (fictitiousCopiesEquivOne e ej)
  local_support i row ej hne := by
    rw [hverts ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩]
    exact S.local_support i row (fictitiousCopiesEquivOne e ej) hne

/-- Definitional unfolding of `LinearCommScheme.comapEquiv`. -/
theorem LinearCommScheme.comapEquiv_def {α₁ α₂ M : Type*} {E₁ : Finset α₁}
    {verts₁ : α₁ → Finset M} {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₁ verts₁ 1) (e : E₂ ≃ E₁)
    (hverts : ∀ x : E₂, verts₂ x.1 = verts₁ (e x).1) :
    S.comapEquiv e hverts =
      { numMsgs := S.numMsgs
        mat := fun i row ej ↦ S.mat i row (fictitiousCopiesEquivOne e ej)
        local_support := fun i row ej hne ↦ by
          rw [hverts ⟨ej.1.1, mem_fictitiousCopies.mp ej.2⟩]
          exact S.local_support i row (fictitiousCopiesEquivOne e ej) hne } := by rfl

/-- `S.comapEquiv e hverts` has the same per-party message counts as `S`. -/
@[simp, grind =]
theorem LinearCommScheme.comapEquiv_numMsgs {α₁ α₂ M : Type*} {E₁ : Finset α₁}
    {verts₁ : α₁ → Finset M} {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₁ verts₁ 1) (e : E₂ ≃ E₁)
    (hverts : ∀ x : E₂, verts₂ x.1 = verts₁ (e x).1) :
    (S.comapEquiv e hverts).numMsgs = S.numMsgs := by rfl

/-- `S.comapEquiv e hverts` transmits the same total number of bits as `S`. -/
@[simp, grind =]
theorem LinearCommScheme.comapEquiv_totalBits {α₁ α₂ M : Type*} [Fintype M]
    {E₁ : Finset α₁} {verts₁ : α₁ → Finset M} {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₁ verts₁ 1) (e : E₂ ≃ E₁)
    (hverts : ∀ x : E₂, verts₂ x.1 = verts₁ (e x).1) :
    (S.comapEquiv e hverts).totalBits = S.totalBits := by
  rw [LinearCommScheme.totalBits_def, LinearCommScheme.totalBits_def]; rfl

/-- Communication transcript of `S.comapEquiv e hverts` equals `S.comm` on the pushed-forward
edge realization. -/
theorem LinearCommScheme.comapEquiv_comm {α₁ α₂ M : Type*} {E₁ : Finset α₁}
    {verts₁ : α₁ → Finset M} {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₁ verts₁ 1) (e : E₂ ≃ E₁)
    (hverts : ∀ x : E₂, verts₂ x.1 = verts₁ (e x).1)
    (ξ : fictitiousCopies E₂ 1 → ZMod 2) :
    (S.comapEquiv e hverts).comm ξ =
      S.comm (fun ej₁ ↦ ξ ((fictitiousCopiesEquivOne e).symm ej₁)) := by
  ext i row
  change ∑ ej₂ : fictitiousCopies E₂ 1,
      S.mat i row (fictitiousCopiesEquivOne e ej₂) * ξ ej₂ =
    ∑ ej₁ : fictitiousCopies E₁ 1,
      S.mat i row ej₁ * ξ ((fictitiousCopiesEquivOne e).symm ej₁)
  rw [← Equiv.sum_comp (fictitiousCopiesEquivOne e)]
  refine Finset.sum_congr rfl fun ej₂ _ ↦ ?_
  rw [Equiv.symm_apply_apply]

/-- Pulling back a blocklength-1 `LinearCommScheme` along a vertex-preserving edge equivalence
preserves `AchievesPerfectOmniscience`. -/
theorem LinearCommScheme.achievesPerfectOmniscience_comapEquiv {α₁ α₂ M : Type*} [DecidableEq M]
    {E₁ : Finset α₁} {verts₁ : α₁ → Finset M} {E₂ : Finset α₂} {verts₂ : α₂ → Finset M}
    (S : LinearCommScheme E₁ verts₁ 1) (e : E₂ ≃ E₁)
    (hverts : ∀ x : E₂, verts₂ x.1 = verts₁ (e x).1)
    (hOmni : S.AchievesPerfectOmniscience) :
    (S.comapEquiv e hverts).AchievesPerfectOmniscience := by
  rw [LinearCommScheme.achievesPerfectOmniscience_iff_injective] at hOmni ⊢
  intro k ξ₁ ξ₂ heq
  have hobs₂ : hypergraphBlockPartyObs E₂ verts₂ 1 k ξ₁ =
      hypergraphBlockPartyObs E₂ verts₂ 1 k ξ₂ := congrArg Prod.fst heq
  have hcomm₂ : (S.comapEquiv e hverts).comm ξ₁ = (S.comapEquiv e hverts).comm ξ₂ :=
    congrArg Prod.snd heq
  let η₁ : fictitiousCopies E₁ 1 → ZMod 2 := fun ej₁ ↦ ξ₁ ((fictitiousCopiesEquivOne e).symm ej₁)
  let η₂ : fictitiousCopies E₁ 1 → ZMod 2 := fun ej₁ ↦ ξ₂ ((fictitiousCopiesEquivOne e).symm ej₁)
  have hcomm₁ : S.comm η₁ = S.comm η₂ := by
    rwa [LinearCommScheme.comapEquiv_comm, LinearCommScheme.comapEquiv_comm] at hcomm₂
  have hobs₁ : hypergraphBlockPartyObs E₁ verts₁ 1 k η₁ =
      hypergraphBlockPartyObs E₁ verts₁ 1 k η₂ := by
    ext t ⟨e₁, he₁⟩
    rcases mem_vertexIncidentEdges.mp he₁ with ⟨he₁E, hk₁⟩
    let x₂ : E₂ := e.symm ⟨e₁, he₁E⟩
    have hx₂_eq : (e x₂).1 = e₁ := congrArg Subtype.val (e.apply_symm_apply ⟨e₁, he₁E⟩)
    have hk₂ : k ∈ verts₂ x₂.1 := by
      rw [hverts x₂, hx₂_eq]
      exact hk₁
    have hx₂_inc : x₂.1 ∈ vertexIncidentEdges E₂ verts₂ k :=
      mem_vertexIncidentEdges.mpr ⟨x₂.2, hk₂⟩
    have hval := congrFun (congrFun hobs₂ t) ⟨x₂.1, hx₂_inc⟩
    rw [hypergraphBlockPartyObs_apply, hypergraphBlockPartyObs_apply] at hval ⊢
    have ht0 : t = 0 := Subsingleton.elim t 0
    subst ht0
    exact hval
  have hη : η₁ = η₂ := hOmni k (Prod.ext hobs₁ hcomm₁)
  ext ej₂
  have hval := congrFun hη (fictitiousCopiesEquivOne e ej₂)
  dsimp [η₁, η₂] at hval
  rwa [Equiv.symm_apply_apply] at hval

end TransportLinearCommScheme

/-! ### 3. Section III, Lemma 5 (`lem:potstar`): Star Hypergraph Linear Communication Scheme -/

section StarHypergraphScheme

/-- Equivalence between a `Finset` coercion `↥s` and `Fin s.card`. -/
def finsetCoeEquivFin {α : Type*} (s : Finset α) : s ≃ Fin s.card where
  toFun x := (Fintype.equivFin s x).cast (Fintype.card_coe s)
  invFun idx := (Fintype.equivFin s).symm (idx.cast (Fintype.card_coe s).symm)
  left_inv x := by simp
  right_inv idx := by simp

/-- The set $\mathcal{E}_i \setminus \mathcal{E}_{i,j}$ of hyperedges in the star hypergraph
$S_i = S_{K_{m,t}, i}$ that do not contain helper party $j$ (Section III, Lemma 5, line 273). -/
def starNonHelperEdges (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ) (i j : M) :
    Finset (Finset M) :=
  (completeStarEdges M t i).filter (fun e ↦ j ∉ e)

/-- Definitional unfolding of `starNonHelperEdges`. -/
theorem starNonHelperEdges_def (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ) (i j : M) :
    starNonHelperEdges M t i j = (completeStarEdges M t i).filter (fun e ↦ j ∉ e) := by rfl

/-- Membership characterization for `starNonHelperEdges M t i j`. -/
@[simp, grind =]
theorem mem_starNonHelperEdges {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ} {i j : M}
    {e : Finset M} :
    e ∈ starNonHelperEdges M t i j ↔ e.card = t ∧ i ∈ e ∧ j ∉ e := by
  rw [starNonHelperEdges_def, Finset.mem_filter, mem_completeStarEdges, and_assoc]

/-- `starNonHelperEdges M t i j` is a subset of `completeStarEdges M t i`. -/
theorem starNonHelperEdges_subset {M : Type*} [Fintype M] [DecidableEq M] (t : ℕ) (i j : M) :
    starNonHelperEdges M t i j ⊆ completeStarEdges M t i :=
  Finset.filter_subset _ _

/-- For $2 \le t$ and $j \ne i$, $|\mathcal{E}_i \setminus \mathcal{E}_{i,j}| =
\binom{m-1}{t-1} - \binom{m-2}{t-2}$ (Section III, Lemma 5, line 273). -/
theorem card_starNonHelperEdges {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ} (ht : 2 ≤ t)
    {i j : M} (hij : j ≠ i) :
    (starNonHelperEdges M t i j).card =
      (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) :=
  card_completeStarEdges_filter_notMem ht hij

/-- Swapped hyperedge $(e \cup \{j\}) \setminus \{l\}$ appearing in anchor $i$'s XOR message for
$e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$ (Section III, Lemma 5, line 273). -/
def starSwapEdge {M : Type*} [DecidableEq M] (j : M) (e : Finset M) (l : M) : Finset M :=
  (insert j e).erase l

/-- Definitional unfolding of `starSwapEdge`. -/
theorem starSwapEdge_def {M : Type*} [DecidableEq M] (j : M) (e : Finset M) (l : M) :
    starSwapEdge j e l = (insert j e).erase l := by rfl

/-- For $e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$ and $l \in e \setminus \{i\}$, the swapped
edge $(e \cup \{j\}) \setminus \{l\}$ lies in $\mathcal{E}_i$ and contains $j$. -/
theorem starSwapEdge_mem_completeStarEdges_and_mem {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} {i j : M} {e : Finset M}
    (he : e ∈ starNonHelperEdges M t i j) {l : M} (hl : l ∈ e.erase i) :
    starSwapEdge j e l ∈ completeStarEdges M t i ∧ j ∈ starSwapEdge j e l := by
  rcases mem_starNonHelperEdges.mp he with ⟨hcard, hie, hje⟩
  rcases Finset.mem_erase.mp hl with ⟨hli, hle⟩
  have hlj : l ≠ j := fun h ↦ hje (h ▸ hle)
  have hl_ins : l ∈ insert j e := Finset.mem_insert_of_mem hle
  have hcard_swap : (starSwapEdge j e l).card = t := by
    rw [starSwapEdge_def, Finset.card_erase_of_mem hl_ins,
      Finset.card_insert_of_notMem hje, hcard]
    omega
  have hi_swap : i ∈ starSwapEdge j e l :=
    Finset.mem_erase.mpr ⟨hli.symm, Finset.mem_insert_of_mem hie⟩
  have hj_swap : j ∈ starSwapEdge j e l :=
    Finset.mem_erase.mpr ⟨hlj.symm, Finset.mem_insert_self j e⟩
  exact ⟨mem_completeStarEdges.mpr ⟨hcard_swap, hi_swap⟩, hj_swap⟩

/-- For $e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$, the map
$l \mapsto (e \cup \{j\}) \setminus \{l\}$ is injective on $e \setminus \{i\}$. -/
theorem injOn_starSwapEdge {M : Type*} [DecidableEq M] (i j : M) (e : Finset M) :
    Set.InjOn (starSwapEdge j e) (e.erase i : Set M) := by
  intro l₁ hl₁ l₂ _ h
  have hl₁_ins : l₁ ∈ insert j e := Finset.mem_insert_of_mem (Finset.mem_erase.mp hl₁).2
  have hl₁_not : l₁ ∉ starSwapEdge j e l₂ := by
    rw [← h, starSwapEdge_def]
    exact Finset.notMem_erase l₁ (insert j e)
  by_contra hne
  exact hl₁_not (Finset.mem_erase.mpr ⟨hne, hl₁_ins⟩)

/-- For $e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$, $e$ does not belong to the image of
$e \setminus \{i\}$ under `starSwapEdge j e`. -/
theorem notMem_image_starSwapEdge {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} {i j : M} {e : Finset M}
    (he : e ∈ starNonHelperEdges M t i j) :
    e ∉ (e.erase i).image (starSwapEdge j e) := by
  intro hmem
  rcases Finset.mem_image.mp hmem with ⟨l, hl, hswap⟩
  have hj_in := (starSwapEdge_mem_completeStarEdges_and_mem he hl).2
  rw [hswap] at hj_in
  exact (mem_starNonHelperEdges.mp he).2.2 hj_in

/-- The set of hyperedges $\{e\} \cup \{(e \cup \{j\}) \setminus \{l\} : l \in e \setminus \{i\}\}$
involved in anchor $i$'s XOR message for $e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$
(Section III, Lemma 5, line 273). -/
def starMsgSupport {M : Type*} [DecidableEq M] (i j : M) (e : Finset M) : Finset (Finset M) :=
  insert e ((e.erase i).image (starSwapEdge j e))

/-- Definitional unfolding of `starMsgSupport`. -/
theorem starMsgSupport_def {M : Type*} [DecidableEq M] (i j : M) (e : Finset M) :
    starMsgSupport i j e = insert e ((e.erase i).image (starSwapEdge j e)) := by rfl

/-- For $e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$, every hyperedge in `starMsgSupport i j e`
belongs to `completeStarEdges M t i`. -/
theorem starMsgSupport_subset_completeStarEdges {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} {i j : M} {e : Finset M}
    (he : e ∈ starNonHelperEdges M t i j) :
    starMsgSupport i j e ⊆ completeStarEdges M t i := by
  intro e' he'
  rw [starMsgSupport_def, Finset.mem_insert, Finset.mem_image] at he'
  rcases he' with rfl | ⟨l, hl, rfl⟩
  · exact starNonHelperEdges_subset t i j he
  · exact (starSwapEdge_mem_completeStarEdges_and_mem he hl).1

/-- Summing any `ξ : Finset M → ZMod 2` over `starMsgSupport i j e` yields the XOR message
$\xi_e + \sum_{l \in e \setminus \{i\}} \xi_{(e \cup \{j\}) \setminus \{l\}}$. -/
theorem sum_starMsgSupport {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} {i j : M} {e : Finset M}
    (he : e ∈ starNonHelperEdges M t i j) (ξ : Finset M → ZMod 2) :
    ∑ e' ∈ starMsgSupport i j e, ξ e' =
      ξ e + ∑ l ∈ e.erase i, ξ (starSwapEdge j e l) := by
  rw [starMsgSupport_def, Finset.sum_insert (notMem_image_starSwapEdge he),
    Finset.sum_image (injOn_starSwapEdge i j e)]

/-- **Lemma 5 (`lem:potstar`, Section III lines 267–278 — linear communication scheme on $S_i$)**:
Explicit blocklength-1 linear communication scheme on the star hypergraph
$S_i = S_{K_{m,t}, i}$ (`completeStarEdges M t i`) with anchor $i$ and helper $j$:
only party $i$ transmits messages, sending one bit
$\xi_e + \sum_{l \in e \setminus \{i\}} \xi_{(e \cup \{j\}) \setminus \{l\}}$ for each
$e \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$. -/
def starLinearCommScheme (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ) (i j : M) :
    LinearCommScheme (completeStarEdges M t i) id 1 where
  numMsgs k := if k = i then (starNonHelperEdges M t i j).card else 0
  mat k row ej :=
    if hk : k = i then
      let e₀ := (finsetCoeEquivFin (starNonHelperEdges M t i j)).symm
        ⟨row.1, by
          have h2 := row.2
          simp only [hk, ↓reduceIte] at h2
          exact h2⟩
      if ej.1.1 ∈ starMsgSupport i j e₀.1 then 1 else 0
    else 0
  local_support k row ej _ := by
    by_cases hk : k = i
    · subst hk
      exact (mem_completeStarEdges.mp (mem_fictitiousCopies.mp ej.2)).2
    · have h2 := row.2
      simp only [hk, ↓reduceIte, Nat.not_lt_zero] at h2

/-- Definitional unfolding of `starLinearCommScheme`. -/
theorem starLinearCommScheme_def (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ) (i j : M) :
    starLinearCommScheme M t i j =
      { numMsgs := fun k ↦ if k = i then (starNonHelperEdges M t i j).card else 0
        mat := fun k row ej ↦
          if hk : k = i then
            let e₀ := (finsetCoeEquivFin (starNonHelperEdges M t i j)).symm
              ⟨row.1, by
                have h2 := row.2
                simp only [hk, ↓reduceIte] at h2
                exact h2⟩
            if ej.1.1 ∈ starMsgSupport i j e₀.1 then 1 else 0
          else 0
        local_support := fun k row ej _ ↦ by
          by_cases hk : k = i
          · subst hk
            exact (mem_completeStarEdges.mp (mem_fictitiousCopies.mp ej.2)).2
          · have h2 := row.2
            simp only [hk, ↓reduceIte, Nat.not_lt_zero] at h2 } := by rfl

/-- Message count per party in `starLinearCommScheme M t i j`. -/
@[simp, grind =]
theorem starLinearCommScheme_numMsgs {M : Type*} [Fintype M] [DecidableEq M]
    (t : ℕ) (i j k : M) :
    (starLinearCommScheme M t i j).numMsgs k =
      if k = i then (starNonHelperEdges M t i j).card else 0 := by rfl

/-- Total communication bits of `starLinearCommScheme M t i j` equal
$|\mathcal{E}_i \setminus \mathcal{E}_{i,j}|$. -/
@[simp, grind =]
theorem starLinearCommScheme_totalBits_eq_card {M : Type*} [Fintype M] [DecidableEq M]
    (t : ℕ) (i j : M) :
    (starLinearCommScheme M t i j).totalBits = (starNonHelperEdges M t i j).card := by
  rw [LinearCommScheme.totalBits_def]
  simp

/-- For $2 \le t$ and $j \ne i$, `starLinearCommScheme M t i j` transmits
$\binom{m-1}{t-1} - \binom{m-2}{t-2}$ bits (Section III, Lemma 5, line 273). -/
theorem starLinearCommScheme_totalBits {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) {i j : M} (hij : j ≠ i) :
    (starLinearCommScheme M t i j).totalBits =
      (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) := by
  rw [starLinearCommScheme_totalBits_eq_card, card_starNonHelperEdges ht hij]

/-- Row index of anchor $i$'s message corresponding to
$e_0 \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$. -/
def starAnchorRowIndex {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ} {i j : M}
    (e₀ : starNonHelperEdges M t i j) :
    Fin ((starLinearCommScheme M t i j).numMsgs i) :=
  ⟨(finsetCoeEquivFin (starNonHelperEdges M t i j) e₀).1, by
    simp only [starLinearCommScheme_numMsgs, ↓reduceIte]
    exact (finsetCoeEquivFin (starNonHelperEdges M t i j) e₀).2⟩

/-- Evaluating anchor $i$'s message in `starLinearCommScheme M t i j` at the row indexed by
$e_0 \in \mathcal{E}_i \setminus \mathcal{E}_{i,j}$. -/
theorem starLinearCommScheme_partyMsg_anchor {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} {i j : M} (e₀ : starNonHelperEdges M t i j)
    (ξ : fictitiousCopies (completeStarEdges M t i) 1 → ZMod 2) :
    (starLinearCommScheme M t i j).partyMsg i ξ (starAnchorRowIndex e₀) =
      ∑ e' ∈ starMsgSupport i j e₀.1,
        if h : e' ∈ completeStarEdges M t i then
          ξ (finsetEquivFictitiousCopiesOne (completeStarEdges M t i) ⟨e', h⟩)
        else 0 := by
  rw [LinearCommScheme.partyMsg_def]
  change ∑ ej : fictitiousCopies (completeStarEdges M t i) 1,
      (starLinearCommScheme M t i j).mat i (starAnchorRowIndex e₀) ej * ξ ej = _
  rw [← Equiv.sum_comp (finsetEquivFictitiousCopiesOne (completeStarEdges M t i))]
  have hsub := starMsgSupport_subset_completeStarEdges e₀.2
  have hrow_symm :
      (finsetCoeEquivFin (starNonHelperEdges M t i j)).symm
        (finsetCoeEquivFin (starNonHelperEdges M t i j) e₀) = e₀ :=
    (finsetCoeEquivFin (starNonHelperEdges M t i j)).symm_apply_apply e₀
  have hstep :
      ∑ e : completeStarEdges M t i,
        (starLinearCommScheme M t i j).mat i (starAnchorRowIndex e₀)
          (finsetEquivFictitiousCopiesOne (completeStarEdges M t i) e) *
          ξ (finsetEquivFictitiousCopiesOne (completeStarEdges M t i) e) =
      ∑ e ∈ completeStarEdges M t i,
        (if e ∈ starMsgSupport i j e₀.1 then (1 : ZMod 2) else 0) *
          (if h : e ∈ completeStarEdges M t i then
            ξ (finsetEquivFictitiousCopiesOne (completeStarEdges M t i) ⟨e, h⟩)
          else 0) := by
    rw [← Finset.sum_attach (s := completeStarEdges M t i)]
    refine Finset.sum_congr rfl fun ⟨e, he⟩ _ ↦ ?_
    dsimp [starLinearCommScheme, starAnchorRowIndex]
    simp only [↓reduceDIte, hrow_symm, he, finsetEquivFictitiousCopiesOne_apply_fst]
  rw [hstep]
  simp_rw [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]

/-- **Lemma 5 (`lem:potstar`, Section III lines 273–276 — Perfect Omniscience on $S_i$)**:
For $2 \le t$ and $j \ne i$, `starLinearCommScheme M t i j` achieves perfect omniscience on the
star hypergraph $S_i = S_{K_{m,t}, i}$. -/
theorem achievesPerfectOmniscience_starLinearCommScheme {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) {i j : M} (hij : j ≠ i) :
    (starLinearCommScheme M t i j).AchievesPerfectOmniscience := by
  rw [LinearCommScheme.achievesPerfectOmniscience_iff_injective]
  intro k ξ₁ ξ₂ heq
  have hobs_eq : hypergraphBlockPartyObs (completeStarEdges M t i) id 1 k ξ₁ =
      hypergraphBlockPartyObs (completeStarEdges M t i) id 1 k ξ₂ := congrArg Prod.fst heq
  have hcomm_eq : (starLinearCommScheme M t i j).comm ξ₁ =
      (starLinearCommScheme M t i j).comm ξ₂ := congrArg Prod.snd heq
  let diff : Finset M → ZMod 2 := fun e ↦
    if h : e ∈ completeStarEdges M t i then
      ξ₁ (finsetEquivFictitiousCopiesOne (completeStarEdges M t i) ⟨e, h⟩) -
        ξ₂ (finsetEquivFictitiousCopiesOne (completeStarEdges M t i) ⟨e, h⟩)
    else 0
  have hobs_zero : ∀ e ∈ completeStarEdges M t i, k ∈ e → diff e = 0 := fun e he hke ↦ by
    have hinc : e ∈ vertexIncidentEdges (completeStarEdges M t i) id k :=
      mem_vertexIncidentEdges.mpr ⟨he, hke⟩
    have hval := congrFun (congrFun hobs_eq 0) ⟨e, hinc⟩
    rw [hypergraphBlockPartyObs_apply, hypergraphBlockPartyObs_apply] at hval
    dsimp [diff]
    simp only [he, ↓reduceDIte, sub_eq_zero]
    exact hval
  have hmsg_zero : ∀ e₀ ∈ starNonHelperEdges M t i j,
      diff e₀ + ∑ l ∈ e₀.erase i, diff (starSwapEdge j e₀ l) = 0 := fun e₀ he₀ ↦ by
    have hrow : (starLinearCommScheme M t i j).partyMsg i ξ₁ (starAnchorRowIndex ⟨e₀, he₀⟩) =
        (starLinearCommScheme M t i j).partyMsg i ξ₂ (starAnchorRowIndex ⟨e₀, he₀⟩) :=
      congrFun (congrFun hcomm_eq i) (starAnchorRowIndex ⟨e₀, he₀⟩)
    rw [starLinearCommScheme_partyMsg_anchor ⟨e₀, he₀⟩ ξ₁,
      starLinearCommScheme_partyMsg_anchor ⟨e₀, he₀⟩ ξ₂, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at hrow
    have hsum_diff : ∑ e' ∈ starMsgSupport i j e₀, diff e' = 0 := by
      rw [← hrow]
      refine Finset.sum_congr rfl fun e' he' ↦ ?_
      have he'_mem := starMsgSupport_subset_completeStarEdges he₀ he'
      dsimp [diff]
      simp only [he'_mem, ↓reduceDIte]
    rwa [sum_starMsgSupport he₀ diff] at hsum_diff
  have hhelper_zero : ∀ e ∈ completeStarEdges M t i, j ∈ e → diff e = 0 := fun e he hje ↦ by
    by_cases hke : k ∈ e
    · exact hobs_zero e he hke
    · rcases mem_completeStarEdges.mp he with ⟨hcard, hie⟩
      have hki : k ≠ i := fun h ↦ hke (h ▸ hie)
      have hkj : k ≠ j := fun h ↦ hke (h ▸ hje)
      let e₀ : Finset M := (insert k e).erase j
      have hj_ins : j ∈ insert k e := Finset.mem_insert_of_mem hje
      have hins_e₀ : insert j e₀ = insert k e := Finset.insert_erase hj_ins
      have he₀_card : e₀.card = t := by
        rw [Finset.card_erase_of_mem hj_ins, Finset.card_insert_of_notMem hke, hcard]
        omega
      have hi_e₀ : i ∈ e₀ :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_insert_of_mem hie⟩
      have hj_not_e₀ : j ∉ e₀ := Finset.notMem_erase j (insert k e)
      have he₀_mem : e₀ ∈ starNonHelperEdges M t i j :=
        mem_starNonHelperEdges.mpr ⟨he₀_card, hi_e₀, hj_not_e₀⟩
      have hk_e₀ : k ∈ e₀ :=
        Finset.mem_erase.mpr ⟨hkj, Finset.mem_insert_self k e⟩
      have hk_erase : k ∈ e₀.erase i :=
        Finset.mem_erase.mpr ⟨hki, hk_e₀⟩
      have hdiff_e₀ : diff e₀ = 0 :=
        hobs_zero e₀ (starNonHelperEdges_subset t i j he₀_mem) hk_e₀
      have hswap_k : starSwapEdge j e₀ k = e := by
        rw [starSwapEdge_def, hins_e₀, Finset.erase_insert hke]
      have hsum_eq : ∑ l ∈ e₀.erase i, diff (starSwapEdge j e₀ l) = diff e := by
        rw [Finset.sum_eq_single k]
        · rw [hswap_k]
        · intro l hl hlk
          have hl_mem := (starSwapEdge_mem_completeStarEdges_and_mem he₀_mem hl).1
          have hk_swap : k ∈ starSwapEdge j e₀ l := by
            rw [starSwapEdge_def, hins_e₀]
            exact Finset.mem_erase.mpr ⟨hlk.symm, Finset.mem_insert_self k e⟩
          exact hobs_zero _ hl_mem hk_swap
        · intro hk_not
          exact False.elim (hk_not hk_erase)
      have hmsg := hmsg_zero e₀ he₀_mem
      rwa [hdiff_e₀, zero_add, hsum_eq] at hmsg
  have hall_zero : ∀ e ∈ completeStarEdges M t i, diff e = 0 := fun e he ↦ by
    by_cases hje : j ∈ e
    · exact hhelper_zero e he hje
    · have he_non : e ∈ starNonHelperEdges M t i j :=
        Finset.mem_filter.mpr ⟨he, hje⟩
      have hmsg := hmsg_zero e he_non
      have hsum_zero : ∑ l ∈ e.erase i, diff (starSwapEdge j e l) = 0 :=
        Finset.sum_eq_zero fun l hl ↦
          hhelper_zero _ (starSwapEdge_mem_completeStarEdges_and_mem he_non hl).1
            (starSwapEdge_mem_completeStarEdges_and_mem he_non hl).2
      rwa [hsum_zero, add_zero] at hmsg
  ext ej
  obtain ⟨⟨e, he⟩, rfl⟩ := (finsetEquivFictitiousCopiesOne (completeStarEdges M t i)).surjective ej
  have h0 := hall_zero e he
  dsimp [diff] at h0
  simp only [he, ↓reduceDIte, sub_eq_zero] at h0
  exact h0

/-- **Singleton Information of Star Hypergraph $S_i$ (Section III, line 282)**:
For $2 \le t$ and $2 \le |\mathcal{M}|$,
$$I_{\mathcal{S}}(X_{\mathcal{M}_{S_i}}) = \frac{t-1}{m-1}|\mathcal{E}_i|
  = \frac{t-1}{m-1}\binom{m-1}{t-1} = \binom{m-2}{t-2}.$$ -/
theorem hypergraphSingletonInfo_completeStarEdges {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ Fintype.card M) (i : M) :
    hypergraphSingletonInfo (completeStarEdges M t i) id =
      ((Fintype.card M - 2).choose (t - 2) : ℝ) := by
  rw [hypergraphSingletonInfo_of_uniform (completeStarEdges M t i) id
    (fun e he ↦ (mem_completeStarEdges.mp he).1),
    card_completeStarEdges (by omega) i,
    star_singletonInfo_choose_identity ht hm]

/-- **Star Hypergraph $S_i$ is Type-$\mathcal{S}$ (Section III, lines 280–284)**:
For $2 \le t \le |\mathcal{M}|$, the star hypergraph $S_i = S_{K_{m,t}, i}$ is
Type-$\mathcal{S}$. -/
theorem isTypeSHypergraph_completeStarEdges {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) (i : M) :
    IsTypeSHypergraph (completeStarEdges M t i) id := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hij⟩ := exists_ne i
  refine (isTypeSHypergraph_of_linearOmniscience_rate hm
    (starLinearCommScheme M t i j)
    (achievesPerfectOmniscience_starLinearCommScheme ht hij) ?_).1
  rw [hypergraphSingletonInfo_completeStarEdges ht hm i,
    card_completeStarEdges (by omega) i,
    starLinearCommScheme_totalBits ht hij,
    Nat.cast_sub (choose_sub_two_le_choose_sub_one ht hm)]
  linarith

/-- **Secret Key Capacity of Star Hypergraph $S_i$ (Section III, lines 280–284)**:
For $2 \le t \le |\mathcal{M}|$, the secret key capacity of $S_i = S_{K_{m,t}, i}$ is
$\binom{m-2}{t-2}$. -/
theorem hypergraphSKCapacity_completeStarEdges {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) (i : M) :
    hypergraphSKCapacity (completeStarEdges M t i) id =
      ((Fintype.card M - 2).choose (t - 2) : ℝ) := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  rw [hypergraphSKCapacity_eq_singletonInfo (completeStarEdges M t i) id hm
    (isTypeSHypergraph_completeStarEdges ht htm i),
    hypergraphSingletonInfo_completeStarEdges ht hm i]

/-- **Lemma 5 (`lem:potstar`, Section III lines 267–284 — with explicit helper $j \ne i$)**:
Using helper $j \ne i$, `starLinearCommScheme M t i j` has $\binom{m-1}{t-1} - \binom{m-2}{t-2}$
bits, achieves perfect omniscience, and generates a blocklength-1 perfect secret key of rate
$\binom{m-2}{t-2}$ achieving the secret key capacity of $S_i$. -/
theorem lemma_potstar_of_ne {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) {i j : M} (hij : j ≠ i) :
    ∃ prot : HypergraphSKProtocol (completeStarEdges M t i) id 1
        ((k : M) → Fin ((starLinearCommScheme M t i j).numMsgs k) → ZMod 2)
        ((Fintype.card M - 2).choose (t - 2)),
      prot.IsPerfect ∧
      prot.comm = (starLinearCommScheme M t i j).comm ∧
      prot.keyRate = ((Fintype.card M - 2).choose (t - 2) : ℝ) ∧
      prot.keyRate = hypergraphSKCapacity (completeStarEdges M t i) id := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have hle : (Fintype.card M - 2).choose (t - 2) ≤ (Fintype.card M - 1).choose (t - 1) :=
    choose_sub_two_le_choose_sub_one ht hm
  have hk₀ : (Fintype.card M - 2).choose (t - 2) +
      (starLinearCommScheme M t i j).totalBits ≤ (completeStarEdges M t i).card * 1 := by
    rw [starLinearCommScheme_totalBits ht hij, card_completeStarEdges (by omega) i, mul_one,
      Nat.add_sub_of_le hle]
  obtain ⟨prot, hperf, hcomm, hrate⟩ :=
    lemma_master_exact Nat.zero_lt_one (starLinearCommScheme M t i j)
      (achievesPerfectOmniscience_starLinearCommScheme ht hij)
      ((Fintype.card M - 2).choose (t - 2)) hk₀
  rw [Nat.cast_one, div_one] at hrate
  refine ⟨prot, hperf, hcomm, hrate, ?_⟩
  rw [hrate, hypergraphSKCapacity_completeStarEdges ht htm i]

/-- **Lemma 5 (`lem:potstar`, Section III lines 267–284)**:
For the star hypergraphical source $X_{\mathcal{M}_{S_i}}$ on $S_i = S_{K_{m,t}, i}$ (with
$2 \le t \le m$), there exists an explicit linear communication scheme of
$\binom{m-1}{t-1} - \binom{m-2}{t-2}$ bits achieving perfect omniscience, and $S_i$ generates a
blocklength-1 perfect secret key of rate $\binom{m-2}{t-2}$ achieving capacity. -/
theorem lemma_potstar {M : Type*} [Fintype M] [DecidableEq M]
    {t : ℕ} (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) (i : M) :
    ∃ (S : LinearCommScheme (completeStarEdges M t i) id 1)
      (prot : HypergraphSKProtocol (completeStarEdges M t i) id 1
        ((k : M) → Fin (S.numMsgs k) → ZMod 2)
        ((Fintype.card M - 2).choose (t - 2))),
      S.AchievesPerfectOmniscience ∧
      S.totalBits =
        (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) ∧
      prot.IsPerfect ∧
      prot.comm = S.comm ∧
      prot.keyRate = ((Fintype.card M - 2).choose (t - 2) : ℝ) ∧
      prot.keyRate = hypergraphSKCapacity (completeStarEdges M t i) id := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨j, hij⟩ := exists_ne i
  obtain ⟨prot, hperf, hcomm, hrate, hcap⟩ := lemma_potstar_of_ne ht htm hij
  exact ⟨starLinearCommScheme M t i j, prot,
    achievesPerfectOmniscience_starLinearCommScheme ht hij,
    starLinearCommScheme_totalBits ht hij, hperf, hcomm, hrate, hcap⟩

end StarHypergraphScheme

/-! ### 4. Section III, Lemma 4 (`lemma:decomposition`) & Appendix B: Star Packing Pieces -/

section StarDecomposition

/-- Each star packing piece `starPackingPiece E t i` is a subset of `fictitiousCopies E t`. -/
theorem starPackingPiece_subset_fictitiousCopies {M : Type*} [LinearOrder M]
    (E : Finset (Finset M)) (t : ℕ) (i : M) :
    starPackingPiece E t i ⊆ fictitiousCopies E t := by
  rw [fictitiousCopies_def]
  exact starPackingPiece_subset E t i

/-- In a $t$-uniform hypergraph, the star packing pieces `starPackingPiece E t i` partition
`fictitiousCopies E t`. -/
theorem biUnion_starPackingPiece_eq_fictitiousCopies {M : Type*} [Fintype M] [LinearOrder M]
    (E : Finset (Finset M)) (t : ℕ) (ht : ∀ e ∈ E, e.card = t) :
    (Finset.univ : Finset M).biUnion (fun i ↦ starPackingPiece E t i) =
      fictitiousCopies E t := by
  rw [fictitiousCopies_def]
  exact biUnion_starPackingPiece E t ht

/-- Every fictitious edge copy in `starPackingPiece (completeUniformEdges M t) t i` projects under
`Prod.fst` to `completeStarEdges M t i`. -/
theorem fst_mem_completeStarEdges_of_mem_starPackingPiece {M : Type*} [Fintype M] [LinearOrder M]
    {t : ℕ} {i : M} {p : Finset M × Fin t}
    (hp : p ∈ starPackingPiece (completeUniformEdges M t) t i) :
    p.1 ∈ completeStarEdges M t i := by
  rw [completeStarEdges_def]
  exact fst_mem_starEdges_of_mem_starPackingPiece (fun _ ↦ card_of_mem_completeUniformEdges) hp

/-- Under `Prod.fst`, the $i$-th star packing piece of $K_{m,t}$ maps onto
`completeStarEdges M t i`. -/
theorem image_fst_starPackingPiece_completeUniformEdges {M : Type*} [Fintype M] [LinearOrder M]
    (t : ℕ) (i : M) :
    (starPackingPiece (completeUniformEdges M t) t i).image Prod.fst =
      completeStarEdges M t i := by
  rw [completeStarEdges_def]
  exact image_fst_starPackingPiece (fun _ ↦ card_of_mem_completeUniformEdges) i

/-- Explicit equivalence between the $i$-th star packing piece
$\mathcal{E}_{(i)} = \mathrm{starPackingPiece}\,(\mathrm{completeUniformEdges}\,M\,t)\,t\,i$ and
the star hypergraph $S_i = \mathrm{completeStarEdges}\,M\,t\,i$ (Lemma 4, Appendix B lines
427–430). -/
def starPackingPieceEquivCompleteStarEdges (M : Type*) [Fintype M] [LinearOrder M]
    (t : ℕ) (i : M) :
    starPackingPiece (completeUniformEdges M t) t i ≃ completeStarEdges M t i :=
  Equiv.ofBijective
    (fun p ↦ ⟨p.1.1, fst_mem_completeStarEdges_of_mem_starPackingPiece p.2⟩)
    ⟨fun p₁ p₂ h ↦ Subtype.ext
      (injOn_fst_starPackingPiece (fun _ ↦ card_of_mem_completeUniformEdges) i p₁.2 p₂.2
        (Subtype.ext_iff.mp h)),
      fun e ↦ by
        have he : e.1 ∈ (starPackingPiece (completeUniformEdges M t) t i).image Prod.fst := by
          rw [image_fst_starPackingPiece_completeUniformEdges t i]; exact e.2
        rcases Finset.mem_image.mp he with ⟨p, hp, hpe⟩
        exact ⟨⟨p, hp⟩, Subtype.ext hpe⟩⟩

/-- Underlying hyperedge of `starPackingPieceEquivCompleteStarEdges M t i p` equals `p.1.1`. -/
@[simp, grind =]
theorem starPackingPieceEquivCompleteStarEdges_coe_fst {M : Type*} [Fintype M] [LinearOrder M]
    (t : ℕ) (i : M) (p : starPackingPiece (completeUniformEdges M t) t i) :
    ((starPackingPieceEquivCompleteStarEdges M t i p) : Finset M) = p.1.1 := by rfl

/-- For $1 \le t$, each star packing piece $\mathcal{E}_{(i)}$ of $K_{m,t}$ has cardinality
$\binom{m-1}{t-1}$. -/
theorem card_starPackingPiece_completeUniformEdges {M : Type*} [Fintype M] [LinearOrder M]
    {t : ℕ} (ht : 1 ≤ t) (i : M) :
    (starPackingPiece (completeUniformEdges M t) t i).card =
      (Fintype.card M - 1).choose (t - 1) := by
  rw [card_starPackingPiece (fun _ ↦ card_of_mem_completeUniformEdges) i,
    ← completeStarEdges_def, card_completeStarEdges ht i]

/-- Explicit blocklength-1 linear communication scheme on the $i$-th star packing piece
$\mathcal{E}_{(i)} = \mathrm{starPackingPiece}\,(\mathrm{completeUniformEdges}\,M\,t)\,t\,i$ with
helper $j$, obtained by transporting `starLinearCommScheme M t i j` along
`starPackingPieceEquivCompleteStarEdges M t i`. -/
def starPieceLinearCommScheme (M : Type*) [Fintype M] [LinearOrder M] (t : ℕ) (i j : M) :
    LinearCommScheme (starPackingPiece (completeUniformEdges M t) t i) Prod.fst 1 :=
  (starLinearCommScheme M t i j).comapEquiv
    (starPackingPieceEquivCompleteStarEdges M t i)
    (fun _ ↦ rfl)

/-- Definitional unfolding of `starPieceLinearCommScheme`. -/
theorem starPieceLinearCommScheme_def (M : Type*) [Fintype M] [LinearOrder M]
    (t : ℕ) (i j : M) :
    starPieceLinearCommScheme M t i j =
      (starLinearCommScheme M t i j).comapEquiv
        (starPackingPieceEquivCompleteStarEdges M t i)
        (fun x ↦ (starPackingPieceEquivCompleteStarEdges_coe_fst t i x).symm) := by rfl

/-- For $2 \le t$ and $j \ne i$, `starPieceLinearCommScheme M t i j` transmits
$\binom{m-1}{t-1} - \binom{m-2}{t-2}$ bits. -/
theorem starPieceLinearCommScheme_totalBits {M : Type*} [Fintype M] [LinearOrder M]
    {t : ℕ} (ht : 2 ≤ t) {i j : M} (hij : j ≠ i) :
    (starPieceLinearCommScheme M t i j).totalBits =
      (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) :=
  starLinearCommScheme_totalBits ht hij

/-- For $2 \le t$ and $j \ne i$, `starPieceLinearCommScheme M t i j` achieves perfect omniscience
on the $i$-th star packing piece $\mathcal{E}_{(i)}$. -/
theorem achievesPerfectOmniscience_starPieceLinearCommScheme {M : Type*} [Fintype M]
    [LinearOrder M] {t : ℕ} (ht : 2 ≤ t) {i j : M} (hij : j ≠ i) :
    (starPieceLinearCommScheme M t i j).AchievesPerfectOmniscience :=
  LinearCommScheme.achievesPerfectOmniscience_comapEquiv
    (starLinearCommScheme M t i j)
    (starPackingPieceEquivCompleteStarEdges M t i)
    (fun _ ↦ rfl)
    (achievesPerfectOmniscience_starLinearCommScheme ht hij)

/-- **Lemma 4 (`lemma:decomposition`, Section III line 256 & Appendix B lines 427–432)**:
At blocklength $t$, the hypergraphical source on $K_{m,t}$ (`completeUniformEdges M t`) admits an
exact disjoint packing into $m$ star hypergraph pieces
$\mathcal{E}_{(l)} = \mathrm{starPackingPiece}\,(\mathrm{completeUniformEdges}\,M\,t)\,t\,l$
($l \in \mathcal{M}$), each isomorphic under `Prod.fst` to
$S_l = \mathrm{completeStarEdges}\,M\,t\,l$ and equipped (for $2 \le t \le m$) with an explicit
linear communication scheme of $\binom{m-1}{t-1} - \binom{m-2}{t-2}$ bits achieving perfect
omniscience and generating a blocklength-1 perfect secret key of $\binom{m-2}{t-2}$ bits. -/
theorem lemma_decomposition_star_packing {M : Type*} [Fintype M] [LinearOrder M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    (∀ l : M, starPackingPiece (completeUniformEdges M t) t l ⊆
      fictitiousCopies (completeUniformEdges M t) t) ∧
    Pairwise (fun l₁ l₂ : M ↦
      Disjoint (starPackingPiece (completeUniformEdges M t) t l₁)
        (starPackingPiece (completeUniformEdges M t) t l₂)) ∧
    (Finset.univ : Finset M).biUnion
      (fun l ↦ starPackingPiece (completeUniformEdges M t) t l) =
      fictitiousCopies (completeUniformEdges M t) t ∧
    (∀ l : M, (starPackingPiece (completeUniformEdges M t) t l).image Prod.fst =
      completeStarEdges M t l) ∧
    (∀ l : M,
      ∃ (S : LinearCommScheme (starPackingPiece (completeUniformEdges M t) t l) Prod.fst 1)
        (prot : HypergraphSKProtocol (starPackingPiece (completeUniformEdges M t) t l) Prod.fst 1
          ((k : M) → Fin (S.numMsgs k) → ZMod 2)
          ((Fintype.card M - 2).choose (t - 2))),
        S.AchievesPerfectOmniscience ∧
        S.totalBits =
          (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) ∧
        prot.IsPerfect ∧
        prot.comm = S.comm ∧
        prot.keyRate = ((Fintype.card M - 2).choose (t - 2) : ℝ)) := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have : Nonempty M := Fintype.card_pos_iff.mp (by omega)
  have : Nontrivial M := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun l ↦ starPackingPiece_subset_fictitiousCopies (completeUniformEdges M t) t l,
    pairwiseDisjoint_starPackingPiece (completeUniformEdges M t) t,
    biUnion_starPackingPiece_eq_fictitiousCopies (completeUniformEdges M t) t
      (fun _ ↦ card_of_mem_completeUniformEdges),
    fun l ↦ image_fst_starPackingPiece_completeUniformEdges t l,
    fun l ↦ ?_⟩
  obtain ⟨j, hjl⟩ := exists_ne l
  have hle : (Fintype.card M - 2).choose (t - 2) ≤ (Fintype.card M - 1).choose (t - 1) :=
    choose_sub_two_le_choose_sub_one ht hm
  have hk₀ : (Fintype.card M - 2).choose (t - 2) +
      (starPieceLinearCommScheme M t l j).totalBits ≤
        (starPackingPiece (completeUniformEdges M t) t l).card * 1 := by
    rw [starPieceLinearCommScheme_totalBits ht hjl,
      card_starPackingPiece_completeUniformEdges (by omega) l, mul_one,
      Nat.add_sub_of_le hle]
  obtain ⟨prot, hperf, hcomm, hrate⟩ :=
    lemma_master_exact Nat.zero_lt_one (starPieceLinearCommScheme M t l j)
      (achievesPerfectOmniscience_starPieceLinearCommScheme ht hjl)
      ((Fintype.card M - 2).choose (t - 2)) hk₀
  rw [Nat.cast_one, div_one] at hrate
  exact ⟨starPieceLinearCommScheme M t l j, prot,
    achievesPerfectOmniscience_starPieceLinearCommScheme ht hjl,
    starPieceLinearCommScheme_totalBits ht hjl, hperf, hcomm, hrate⟩

end StarDecomposition

/-! ### 5. Section III, Lemma 3 (`lem:typescomp`) and Theorem 6 (`thm:kmt`) -/

section CompleteUniformCapacityAndProtocol

universe u

/-- Canonical `LinearOrder` on any finite type `M` with `[Fintype M] [DecidableEq M]`, lifted from
`Fintype.equivFin M` while preserving the existing `DecidableEq M` instance. -/
@[reducible]
def fintypeLinearOrder (M : Type*) [Fintype M] [DecidableEq M] : LinearOrder M :=
  let e := Fintype.equivFin M
  let L := LinearOrder.lift' e e.injective
  { L with
    toDecidableEq := inferInstance
    compare a b := @compareOfLessAndEq M a b L.toLT (L.toDecidableLT a b) inferInstance
    compare_eq_compareOfLessAndEq _ _ := rfl }

/-- Singleton-partition information $I_{\mathcal{S}}(X_{\mathcal{M}})$ of the complete $t$-uniform
hypergraph $K_{m,t}$ (`completeUniformEdges M t`):
$$I_{\mathcal{S}}(X_{\mathcal{M}}) = \frac{t-1}{m-1}\binom{m}{t}.$$ -/
theorem hypergraphSingletonInfo_completeUniformEdges (M : Type*) [Fintype M] [DecidableEq M]
    (t : ℕ) :
    hypergraphSingletonInfo (completeUniformEdges M t) id =
      ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * ((Fintype.card M).choose t : ℝ) := by
  rw [hypergraphSingletonInfo_of_uniform (completeUniformEdges M t) id
    (fun _ ↦ card_of_mem_completeUniformEdges), card_completeUniformEdges]

/-- Indexed star packing pieces $\mathcal{E}_{(l)} \subseteq \mathcal{E}^{(t)}$ of $K_{m,t}$ for
$l \in \mathrm{Fin}\,|\mathcal{M}|$. -/
def completeUniformStarPiece (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ)
    (l : Fin (Fintype.card M)) : Finset (Finset M × Fin t) :=
  @starPackingPiece M (fintypeLinearOrder M) (completeUniformEdges M t) t
    ((Fintype.equivFin M).symm l)

/-- Definitional unfolding of `completeUniformStarPiece`. -/
theorem completeUniformStarPiece_def (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ)
    (l : Fin (Fintype.card M)) :
    completeUniformStarPiece M t l =
      @starPackingPiece M (fintypeLinearOrder M) (completeUniformEdges M t) t
        ((Fintype.equivFin M).symm l) := by rfl

/-- Each indexed star piece `completeUniformStarPiece M t l` is a subset of
`fictitiousCopies (completeUniformEdges M t) t`. -/
theorem completeUniformStarPiece_subset (M : Type*) [Fintype M] [DecidableEq M] (t : ℕ)
    (l : Fin (Fintype.card M)) :
    completeUniformStarPiece M t l ⊆ fictitiousCopies (completeUniformEdges M t) t := by
  let _ : LinearOrder M := fintypeLinearOrder M
  exact starPackingPiece_subset_fictitiousCopies (completeUniformEdges M t) t
    ((Fintype.equivFin M).symm l)

/-- The indexed star pieces `completeUniformStarPiece M t l` are pairwise disjoint. -/
theorem pairwiseDisjoint_completeUniformStarPiece (M : Type*) [Fintype M] [DecidableEq M]
    (t : ℕ) :
    Pairwise (fun l₁ l₂ : Fin (Fintype.card M) ↦
      Disjoint (completeUniformStarPiece M t l₁) (completeUniformStarPiece M t l₂)) := by
  let _ : LinearOrder M := fintypeLinearOrder M
  intro l₁ l₂ hne
  exact pairwiseDisjoint_starPackingPiece (completeUniformEdges M t) t
    ((Fintype.equivFin M).symm.injective.ne hne)

/-- For $1 \le t$, each indexed star piece `completeUniformStarPiece M t l` has cardinality
$\binom{m-1}{t-1}$. -/
theorem card_completeUniformStarPiece {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 1 ≤ t) (l : Fin (Fintype.card M)) :
    (completeUniformStarPiece M t l).card = (Fintype.card M - 1).choose (t - 1) := by
  let _ : LinearOrder M := fintypeLinearOrder M
  exact card_starPackingPiece_completeUniformEdges ht ((Fintype.equivFin M).symm l)

/-- Helper vertex in `M` distinct from `(Fintype.equivFin M).symm l` when $2 \le |\mathcal{M}|$. -/
def helperPartyOfFin {M : Type*} [Fintype M]
    (hm : 2 ≤ Fintype.card M) (l : Fin (Fintype.card M)) : M :=
  (Fintype.equivFin M).symm
    (if l.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩)

/-- `helperPartyOfFin hm l` is distinct from `(Fintype.equivFin M).symm l`. -/
theorem helperPartyOfFin_ne {M : Type*} [Fintype M]
    (hm : 2 ≤ Fintype.card M) (l : Fin (Fintype.card M)) :
    helperPartyOfFin hm l ≠ (Fintype.equivFin M).symm l := by
  dsimp [helperPartyOfFin]
  refine (Fintype.equivFin M).symm.injective.ne ?_
  by_cases h0 : l.1 = 0
  · simp only [h0, ↓reduceIte, ne_eq, Fin.ext_iff]
    omega
  · simp only [h0, ↓reduceIte, ne_eq, Fin.ext_iff]
    exact Ne.symm h0

/-- Linear communication scheme on the $l$-th star piece `completeUniformStarPiece M t l`. -/
def completeUniformPieceScheme (M : Type*) [Fintype M] [DecidableEq M] {t : ℕ}
    (hm : 2 ≤ Fintype.card M) (l : Fin (Fintype.card M)) :
    LinearCommScheme (completeUniformStarPiece M t l) (fun ej ↦ id ej.1) 1 :=
  @starPieceLinearCommScheme M _ (fintypeLinearOrder M) t
    ((Fintype.equivFin M).symm l) (helperPartyOfFin hm l)

/-- For $2 \le t$ and $2 \le |\mathcal{M}|$, `completeUniformPieceScheme M hm l` transmits
$\binom{m-1}{t-1} - \binom{m-2}{t-2}$ bits. -/
theorem completeUniformPieceScheme_totalBits {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (hm : 2 ≤ Fintype.card M) (l : Fin (Fintype.card M)) :
    (completeUniformPieceScheme M (t := t) hm l).totalBits =
      (Fintype.card M - 1).choose (t - 1) - (Fintype.card M - 2).choose (t - 2) := by
  let _ : LinearOrder M := fintypeLinearOrder M
  exact starPieceLinearCommScheme_totalBits ht (helperPartyOfFin_ne hm l)

/-- For $2 \le t$ and $2 \le |\mathcal{M}|$, `completeUniformPieceScheme M hm l` achieves perfect
omniscience on `completeUniformStarPiece M t l`. -/
theorem achievesPerfectOmniscience_completeUniformPieceScheme {M : Type*} [Fintype M]
    [DecidableEq M] {t : ℕ} (ht : 2 ≤ t) (hm : 2 ≤ Fintype.card M)
    (l : Fin (Fintype.card M)) :
    (completeUniformPieceScheme M (t := t) hm l).AchievesPerfectOmniscience := by
  let _ : LinearOrder M := fintypeLinearOrder M
  exact achievesPerfectOmniscience_starPieceLinearCommScheme ht (helperPartyOfFin_ne hm l)

/-- **Lemma 3 (`lem:typescomp`, Section III lines 232–240)**:
For $2 \le t \le |\mathcal{M}|$, the complete $t$-uniform hypergraph $K_{m,t}$
(`completeUniformEdges M t`) is Type-$\mathcal{S}$, and the secret key capacity of the
hypergraphical source on $K_{m,t}$ is given by
$$C_{\mathrm{SK}}(K_{m,t}) = \frac{t-1}{m-1}\binom{m}{t}.$$ -/
theorem lemma_typescomp {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    IsTypeSHypergraph (completeUniformEdges M t) id ∧
      hypergraphSKCapacity (completeUniformEdges M t) id =
        ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * ((Fintype.card M).choose t : ℝ) := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have hne : ∀ e ∈ completeUniformEdges M t, (id e).Nonempty := fun e he ↦
    Finset.card_pos.mp (by change 0 < e.card; rw [card_of_mem_completeUniformEdges he]; omega)
  have hle : (Fintype.card M - 2).choose (t - 2) ≤ (Fintype.card M - 1).choose (t - 1) :=
    choose_sub_two_le_choose_sub_one ht hm
  have hsum_rate :
      (∑ l : Fin (Fintype.card M),
        (((completeUniformStarPiece M t l).card : ℝ) -
          ((completeUniformPieceScheme M (t := t) hm l).totalBits : ℝ))) / (t : ℝ) =
      hypergraphSingletonInfo (completeUniformEdges M t) id := by
    have hterm : ∀ l : Fin (Fintype.card M),
        ((completeUniformStarPiece M t l).card : ℝ) -
          ((completeUniformPieceScheme M (t := t) hm l).totalBits : ℝ) =
        ((Fintype.card M - 2).choose (t - 2) : ℝ) := fun l ↦ by
      rw [card_completeUniformStarPiece (by omega) l,
        completeUniformPieceScheme_totalBits ht hm l, Nat.cast_sub hle]
      linarith
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_div_right_comm, complete_uniform_rate_choose_identity ht hm,
      hypergraphSingletonInfo_completeUniformEdges]
  have hcrit := isTypeSHypergraph_of_packed_linearOmniscience_rate hm hne
    (by omega : 0 < t)
    (completeUniformStarPiece_subset M t)
    (pairwiseDisjoint_completeUniformStarPiece M t)
    (completeUniformPieceScheme M (t := t) hm)
    (achievesPerfectOmniscience_completeUniformPieceScheme ht hm)
    (le_of_eq hsum_rate.symm)
  refine ⟨hcrit.1, ?_⟩
  rw [hcrit.2.1, hypergraphSingletonInfo_completeUniformEdges]

/-- The complete $t$-uniform hypergraph $K_{m,t}$ is Type-$\mathcal{S}$ for
$2 \le t \le |\mathcal{M}|$ (Section III, line 230 & Lemma 3). -/
theorem isTypeSHypergraph_completeUniformEdges {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    IsTypeSHypergraph (completeUniformEdges M t) id :=
  (lemma_typescomp ht htm).1

/-- Secret key capacity formula for $K_{m,t}$ (Section III, Lemma 3, line 233):
$C_{\mathrm{SK}}(K_{m,t}) = \frac{t-1}{m-1}\binom{m}{t}$. -/
theorem hypergraphSKCapacity_completeUniformEdges {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    hypergraphSKCapacity (completeUniformEdges M t) id =
      ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * ((Fintype.card M).choose t : ℝ) :=
  (lemma_typescomp ht htm).2

/-- Blocklength-1 perfect secret key protocol on the $l$-th star packing piece
`completeUniformStarPiece M t l`, generating $\binom{m-2}{t-2}$ key bits. -/
def completeUniformPieceSKProtocol (M : Type*) [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) (l : Fin (Fintype.card M)) :
    HypergraphSKProtocol (completeUniformStarPiece M t l) (fun ej ↦ id ej.1) 1
      ((k : M) → Fin ((completeUniformPieceScheme M (t := t) (le_trans ht htm) l).numMsgs k) →
        ZMod 2)
      ((Fintype.card M - 2).choose (t - 2)) :=
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have hle : (Fintype.card M - 2).choose (t - 2) ≤ (Fintype.card M - 1).choose (t - 1) :=
    choose_sub_two_le_choose_sub_one ht hm
  have hk₀ : (Fintype.card M - 2).choose (t - 2) +
      (completeUniformPieceScheme M (t := t) hm l).totalBits ≤
        (completeUniformStarPiece M t l).card * 1 := by
    rw [completeUniformPieceScheme_totalBits ht hm l,
      card_completeUniformStarPiece (by omega) l, mul_one, Nat.add_sub_of_le hle]
  (lemma_master_exact Nat.zero_lt_one (completeUniformPieceScheme M (t := t) hm l)
    (achievesPerfectOmniscience_completeUniformPieceScheme ht hm l)
    ((Fintype.card M - 2).choose (t - 2)) hk₀).choose

/-- Each star-piece protocol `completeUniformPieceSKProtocol M ht htm l` is a perfect secret key
protocol. -/
theorem isPerfect_completeUniformPieceSKProtocol {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) (l : Fin (Fintype.card M)) :
    (completeUniformPieceSKProtocol M ht htm l).IsPerfect := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  have hle : (Fintype.card M - 2).choose (t - 2) ≤ (Fintype.card M - 1).choose (t - 1) :=
    choose_sub_two_le_choose_sub_one ht hm
  have hk₀ : (Fintype.card M - 2).choose (t - 2) +
      (completeUniformPieceScheme M (t := t) hm l).totalBits ≤
        (completeUniformStarPiece M t l).card * 1 := by
    rw [completeUniformPieceScheme_totalBits ht hm l,
      card_completeUniformStarPiece (by omega) l, mul_one, Nat.add_sub_of_le hle]
  exact (lemma_master_exact Nat.zero_lt_one (completeUniformPieceScheme M (t := t) hm l)
    (achievesPerfectOmniscience_completeUniformPieceScheme ht hm l)
    ((Fintype.card M - 2).choose (t - 2)) hk₀).choose_spec.1

/-- **Theorem 6 (`thm:kmt`, Section III lines 288–298 — Explicit Packed Protocol for $K_{m,t}$)**:
The explicit blocklength-$t$ perfect secret key generation protocol on $K_{m,t}$
(`completeUniformEdges M t`) obtained by packing the $m$ star-piece protocols across the
decomposition of Lemma 4 via Lemma 2 (`packedHypergraphSKProtocol`). -/
def completeUniformPerfectSKProtocol (M : Type*) [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    HypergraphSKProtocol (completeUniformEdges M t) id t
      (∀ l : Fin (Fintype.card M),
        (k : M) → Fin ((completeUniformPieceScheme M (t := t) (le_trans ht htm) l).numMsgs k) →
          ZMod 2)
      (∑ _l : Fin (Fintype.card M), (Fintype.card M - 2).choose (t - 2)) :=
  packedHypergraphSKProtocol
    (completeUniformStarPiece_subset M t)
    (completeUniformPieceSKProtocol M ht htm)

/-- Definitional unfolding of `completeUniformPerfectSKProtocol`. -/
theorem completeUniformPerfectSKProtocol_def (M : Type*) [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    completeUniformPerfectSKProtocol M ht htm =
      packedHypergraphSKProtocol
        (completeUniformStarPiece_subset M t)
        (completeUniformPieceSKProtocol M ht htm) := by rfl

/-- `completeUniformPerfectSKProtocol M ht htm` is a perfect secret key protocol on $K_{m,t}$ at
blocklength $t$. -/
theorem isPerfect_completeUniformPerfectSKProtocol {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    (completeUniformPerfectSKProtocol M ht htm).IsPerfect :=
  (lemma_packedkeys (by omega : 0 < t)
    (completeUniformStarPiece_subset M t)
    (pairwiseDisjoint_completeUniformStarPiece M t)
    (completeUniformPieceSKProtocol M ht htm)
    (isPerfect_completeUniformPieceSKProtocol ht htm)).1

/-- The secret key rate of `completeUniformPerfectSKProtocol M ht htm` equals
$\frac{m}{t}\binom{m-2}{t-2} = \frac{t-1}{m-1}\binom{m}{t}$ (Equation (4), line 295). -/
theorem keyRate_completeUniformPerfectSKProtocol {M : Type*} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    (completeUniformPerfectSKProtocol M ht htm).keyRate =
      ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * ((Fintype.card M).choose t : ℝ) := by
  have hm : 2 ≤ Fintype.card M := le_trans ht htm
  rw [completeUniformPerfectSKProtocol_def, packedHypergraphSKProtocol_keyRate,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_right_comm, complete_uniform_rate_choose_identity ht hm]

/-- `completeUniformPerfectSKProtocol M ht htm` achieves the secret key capacity of $K_{m,t}$. -/
theorem keyRate_completeUniformPerfectSKProtocol_eq_capacity {M : Type*} [Fintype M]
    [DecidableEq M] {t : ℕ} (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    (completeUniformPerfectSKProtocol M ht htm).keyRate =
      hypergraphSKCapacity (completeUniformEdges M t) id := by
  rw [keyRate_completeUniformPerfectSKProtocol ht htm,
    hypergraphSKCapacity_completeUniformEdges ht htm]

/-- **Theorem 6 (`thm:kmt`, Section III lines 288–298)**:
For $2 \le t \le |\mathcal{M}|$, there is an explicit blocklength-$t$ perfect secret key generation
scheme for the complete $t$-uniform hypergraph $K_{m,t}$ (`completeUniformEdges M t`) that achieves
the secret key capacity $C_{\mathrm{SK}}(K_{m,t}) = \frac{t-1}{m-1}\binom{m}{t}$. -/
theorem theorem_kmt {M : Type u} [Fintype M] [DecidableEq M] {t : ℕ}
    (ht : 2 ≤ t) (htm : t ≤ Fintype.card M) :
    ∃ (F : Type u) (_ : Fintype F) (k : ℕ)
      (prot : HypergraphSKProtocol (completeUniformEdges M t) id t F k),
      prot.IsPerfect ∧
      prot.keyRate = hypergraphSKCapacity (completeUniformEdges M t) id ∧
      prot.keyRate =
        ((t : ℝ) - 1) / ((Fintype.card M : ℝ) - 1) * ((Fintype.card M).choose t : ℝ) :=
  ⟨_, inferInstance, _, completeUniformPerfectSKProtocol M ht htm,
    isPerfect_completeUniformPerfectSKProtocol ht htm,
    keyRate_completeUniformPerfectSKProtocol_eq_capacity ht htm,
    keyRate_completeUniformPerfectSKProtocol ht htm⟩

/-! ### 6. Concrete Benchmark Verification on $K_{4, 3}$ (Appendix B, line 429) -/

/-- For the complete $3$-uniform hypergraph $K_{4,3}$ on `Fin 4` ($m = 4, t = 3$, the running
example of Appendix B line 429), $K_{4,3}$ is Type-$\mathcal{S}$, its secret key capacity is
$\frac{2}{3}\binom{4}{3} = \frac{8}{3}$ bits, and `completeUniformPerfectSKProtocol` generates an
8-bit perfect secret key over blocklength $3$ achieving rate $\frac{8}{3}$. -/
theorem completeUniform_K4_3_benchmark :
    IsTypeSHypergraph (completeUniformEdges (Fin 4) 3) id ∧
    hypergraphSKCapacity (completeUniformEdges (Fin 4) 3) id = 8 / 3 ∧
    (completeUniformPerfectSKProtocol (Fin 4) (t := 3) (by decide) (by decide)).IsPerfect ∧
    (completeUniformPerfectSKProtocol (Fin 4) (t := 3) (by decide) (by decide)).keyRate =
      8 / 3 := by
  refine ⟨isTypeSHypergraph_completeUniformEdges (by decide) (by decide), ?_,
    isPerfect_completeUniformPerfectSKProtocol (by decide) (by decide), ?_⟩
  · rw [hypergraphSKCapacity_completeUniformEdges (by decide) (by decide), Fintype.card_fin]
    norm_num
  · rw [keyRate_completeUniformPerfectSKProtocol (by decide) (by decide), Fintype.card_fin]
    norm_num

end CompleteUniformCapacityAndProtocol

end Papers.arxiv_2601_10697

end
