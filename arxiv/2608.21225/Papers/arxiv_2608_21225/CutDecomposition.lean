module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Dravec, Daniel P. Johnston, Sandi
   Klavžar, "Domination game and total domination game played on Sierpiński graphs",
   arXiv:2608.21225, https://arxiv.org/abs/2608.21225. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DominationGame.Cutting
public import PaperLib.Combinatorics.SimpleGraph.DominationGame.UnionPartition
public import Papers.arxiv_2608_21225.PendantGames

/-!
# Inter-$2$-Block Cut Graph $G_{n,p}$ and Component Decomposition of $S_p^n$

The inter-$2$-block edge set $E_2$ of the classical Sierpiński graph
$S_p^n = ((⊤ : \mathrm{SimpleGraph}\;(\mathrm{Fin}\;p)).\mathrm{sierpinskiGraph}\;n)$, the cut
graph $G_{n,p}$ obtained by cutting every edge in $E_2$ with pre-dominated pendant vertices, the
explicit graph isomorphism decomposing $G_{n,p}$ into $p$ copies of $\Gamma_p^-$ on extreme
$(n - 2)$-prefixes and $p^{n-2} - p$ copies of $\Gamma_p$ on non-extreme prefixes, and the exact
cardinality $|E_2| = (p^{n-1} - p) / 2$ (including $|E_2| = 12$ on $S_3^4$).

## Main declarations

- **Inter-$2$-block edge set $E_2$**:
  - `Papers.arxiv_2608_21225.sierpinskiInterTwoBlockEdges`,
    `Papers.arxiv_2608_21225.sierpinskiInterTwoBlockEdges_def`,
    `Papers.arxiv_2608_21225.mk_mem_sierpinskiInterTwoBlockEdges_iff`,
    `Papers.arxiv_2608_21225.mk_mem_sierpinskiInterTwoBlockEdges_iff_sierpinskiPrefix_ne`,
    `Papers.arxiv_2608_21225.sierpinskiInterTwoBlockEdges_of_le_two`,
    `Papers.arxiv_2608_21225.instDecidableMemSierpinskiInterTwoBlockEdges`,
    `Papers.arxiv_2608_21225.ncard_sierpinskiInterTwoBlockEdges_eq`,
    `Papers.arxiv_2608_21225.ncard_sierpinskiInterTwoBlockEdges_three_four`.
- **Cut graph $G_{n,p}$ and component models**:
  - `Papers.arxiv_2608_21225.sierpinskiCutGraph`,
    `Papers.arxiv_2608_21225.sierpinskiCutGraph_def`,
    `Papers.arxiv_2608_21225.instDecidableRelSierpinskiCutGraphAdj`,
    `Papers.arxiv_2608_21225.sierpinskiCutGraphPendants`,
    `Papers.arxiv_2608_21225.sierpinskiCutGraphPendants_def`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentVertex`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentVertex_def`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentVertex_of_mem`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentVertex_of_notMem`,
    `Papers.arxiv_2608_21225.instFintypeSierpinskiCutComponentVertex`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponent`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponent_def`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentIsoOfMem`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentIsoOfNotMem`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentPendants`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentPendants_def`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentIsoOfMem_image_pendants`,
    `Papers.arxiv_2608_21225.sierpinskiCutComponentIsoOfNotMem_image_pendants`,
    `Papers.arxiv_2608_21225.ncard_sierpinskiExtremeSet_sub_two`,
    `Papers.arxiv_2608_21225.ncard_compl_sierpinskiExtremeSet_sub_two`.
- **Component decomposition isomorphism**:
  - `Papers.arxiv_2608_21225.sierpinskiCutGraphIsoSigma`,
    `Papers.arxiv_2608_21225.sierpinskiCutGraphIsoSigma_image_pendants`.

## Source correspondence

Corresponds to `arXiv:2608.21225` (`main.tex`):
- Section 3 cut construction $E_2$, $G_{n,p}$, and decomposition into $p$ copies of $\Gamma_p^-$
  and $p^{n-2} - p$ copies of $\Gamma_p$ (`\label{sec:dom-game}`, `main.tex:362-369`):
  `sierpinskiInterTwoBlockEdges`,
  `Papers.arxiv_2608_21225.sierpinskiCutGraph`,
  `Papers.arxiv_2608_21225.sierpinskiCutGraphIsoSigma`,
  `Papers.arxiv_2608_21225.ncard_sierpinskiExtremeSet_sub_two`,
  `Papers.arxiv_2608_21225.ncard_compl_sierpinskiExtremeSet_sub_two`,
  `Papers.arxiv_2608_21225.ncard_sierpinskiInterTwoBlockEdges_eq`,
  `Papers.arxiv_2608_21225.ncard_sierpinskiInterTwoBlockEdges_three_four`.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_21225

open SimpleGraph

/-! ### 1. Inter-$2$-Block Edge Set $E_2$, Cut Graph $G_{n,p}$, and Component Models -/

section CutGraphDefs

/-- The set $E_2$ of edges of `((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)` with split coordinate
`h.1 + 2 < n`. -/
def sierpinskiInterTwoBlockEdges (p n : ℕ) : Set (Sym2 (Fin n → Fin p)) :=
  {e | ∃ (u v : Fin n → Fin p) (h : Fin n), e = s(u, v) ∧ h.1 + 2 < n ∧
    (∀ t : Fin n, t < h → u t = v t) ∧ u h ≠ v h ∧ (∀ t : Fin n, h < t → u t = v h ∧ v t = u h)}

/-- Definitional expansion of `sierpinskiInterTwoBlockEdges`. -/
theorem sierpinskiInterTwoBlockEdges_def (p n : ℕ) : sierpinskiInterTwoBlockEdges p n =
    {e | ∃ (u v : Fin n → Fin p) (h : Fin n), e = s(u, v) ∧ h.1 + 2 < n ∧
      (∀ t : Fin n, t < h → u t = v t) ∧ u h ≠ v h ∧
      (∀ t : Fin n, h < t → u t = v h ∧ v t = u h)} := by rfl

/-- Split-coordinate characterization of `s(u, v) ∈ sierpinskiInterTwoBlockEdges p n`. -/
@[simp, grind =] theorem mk_mem_sierpinskiInterTwoBlockEdges_iff {p n : ℕ}
    {u v : Fin n → Fin p} : s(u, v) ∈ sierpinskiInterTwoBlockEdges p n ↔
      ∃ h : Fin n, h.1 + 2 < n ∧ (∀ t : Fin n, t < h → u t = v t) ∧ u h ≠ v h ∧
        (∀ t : Fin n, h < t → u t = v h ∧ v t = u h) := by
  refine ⟨fun ⟨u', v', h, heq, hh, hlt, hne, hgt⟩ ↦ ?_,
    fun ⟨h, hh, hlt, hne, hgt⟩ ↦ ⟨u, v, h, rfl, hh, hlt, hne, hgt⟩⟩
  rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h, hh, hlt, hne, hgt⟩
  · exact ⟨h, hh, fun t ht ↦ (hlt t ht).symm, hne.symm, fun t ht ↦ ⟨(hgt t ht).2, (hgt t ht).1⟩⟩

private lemma mk_mem_sierpinskiInterTwoBlockEdges_iff_adj_and_exists {p n : ℕ}
    {u v : Fin n → Fin p} : s(u, v) ∈ sierpinskiInterTwoBlockEdges p n ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v ∧
        ∃ j : Fin n, j.1 + 2 < n ∧ u j ≠ v j := by
  rw [mk_mem_sierpinskiInterTwoBlockEdges_iff, sierpinskiGraph_top_adj]
  refine ⟨fun ⟨h, hh, hlt, hne, hgt⟩ ↦ ⟨⟨h, hlt, hne, hgt⟩, ⟨h, hh, hne⟩⟩, ?_⟩
  rintro ⟨⟨h, hlt, hne, hgt⟩, ⟨j, hj, hnej⟩⟩
  have hle : h ≤ j := le_of_not_gt fun hgt_jh ↦ hnej (hlt j hgt_jh)
  exact ⟨h, by simp only [Fin.le_def] at hle; omega, hlt, hne, hgt⟩

/-- For `hk : 2 ≤ n`, `s(u, v) ∈ E_2` iff `u, v` are adjacent with distinct `(n - 2)`-prefixes. -/
theorem mk_mem_sierpinskiInterTwoBlockEdges_iff_sierpinskiPrefix_ne {p n : ℕ} (hk : 2 ≤ n)
    {u v : Fin n → Fin p} : s(u, v) ∈ sierpinskiInterTwoBlockEdges p n ↔
      ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v ∧
        sierpinskiPrefix hk u ≠ sierpinskiPrefix hk v := by
  rw [mk_mem_sierpinskiInterTwoBlockEdges_iff_adj_and_exists]
  refine and_congr_right' ⟨fun ⟨j, hj, hne⟩ heq ↦
    hne (by simpa [sierpinskiPrefix_apply] using congr_fun heq ⟨j.1, by omega⟩), fun hne ↦ ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne; have hjlt := j.isLt
  exact ⟨⟨j.1, by omega⟩, by dsimp; omega, by simpa [sierpinskiPrefix_apply] using hj⟩

/-- When `n ≤ 2`, `sierpinskiInterTwoBlockEdges p n` is empty. -/
theorem sierpinskiInterTwoBlockEdges_of_le_two {p n : ℕ} (hn : n ≤ 2) :
    sierpinskiInterTwoBlockEdges p n = ∅ := by
  ext e; refine Sym2.ind (fun u v ↦ ?_) e
  simp only [mk_mem_sierpinskiInterTwoBlockEdges_iff, Set.mem_empty_iff_false, iff_false,
    not_exists, not_and]; intro h hh; omega

/-- Computable decidability of membership in `sierpinskiInterTwoBlockEdges p n`. -/
instance instDecidableMemSierpinskiInterTwoBlockEdges (p n : ℕ) :
    DecidablePred (· ∈ sierpinskiInterTwoBlockEdges p n) := fun e ↦
  let pred : (Fin n → Fin p) → (Fin n → Fin p) → Bool := fun u v ↦
    decide (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Adj u v ∧
      ∃ j : Fin n, j.1 + 2 < n ∧ u j ≠ v j)
  have hsymm : ∀ u v, pred u v = pred v u := fun u v ↦
    decide_eq_decide.mpr (and_congr (((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).adj_comm u v)
      (exists_congr fun _ ↦ and_congr_right' ne_comm))
  decidable_of_iff (Sym2.lift ⟨pred, hsymm⟩ e = true) <| Sym2.ind (fun u v ↦ by
    simp only [Sym2.lift_mk, pred, decide_eq_true_eq,
      mk_mem_sierpinskiInterTwoBlockEdges_iff_adj_and_exists]) e

/-- The cut graph $G_{n,p}$ obtained from $S_p^n$ by cutting `sierpinskiInterTwoBlockEdges p n`. -/
def sierpinskiCutGraph (p n : ℕ) : SimpleGraph ((Fin n → Fin p) ⊕
    {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
      s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n}) :=
  ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).pendantCutEdgeSet
    (sierpinskiInterTwoBlockEdges p n)

/-- Definitional expansion of `sierpinskiCutGraph`. -/
theorem sierpinskiCutGraph_def (p n : ℕ) : sierpinskiCutGraph p n =
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).pendantCutEdgeSet
      (sierpinskiInterTwoBlockEdges p n) := by rfl

/-- Decidable adjacency for `sierpinskiCutGraph p n`. -/
instance instDecidableRelSierpinskiCutGraphAdj (p n : ℕ) :
    DecidableRel (sierpinskiCutGraph p n).Adj := fun x y ↦
  decidable_of_iff
    ((((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).pendantCutEdgeSet
      (sierpinskiInterTwoBlockEdges p n)).Adj x y)
    (by rw [sierpinskiCutGraph_def])

/-- The set of pre-dominated pendant vertices of `sierpinskiCutGraph p n`. -/
def sierpinskiCutGraphPendants (p n : ℕ) : Set ((Fin n → Fin p) ⊕
    {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
      s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n}) :=
  ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).pendantCutEdgeSetPendants
    (sierpinskiInterTwoBlockEdges p n)

/-- Definitional expansion of `sierpinskiCutGraphPendants`. -/
theorem sierpinskiCutGraphPendants_def (p n : ℕ) : sierpinskiCutGraphPendants p n =
    ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).pendantCutEdgeSetPendants
      (sierpinskiInterTwoBlockEdges p n) := by rfl

/-- Scoped computable decidability of membership in `SimpleGraph.sierpinskiExtremeSet p n`. -/
scoped instance instDecidableMemSierpinskiExtremeSet (p n : ℕ) :
    DecidablePred (· ∈ sierpinskiExtremeSet p n) :=
  fun u ↦ decidable_of_iff (∃ i : Fin p, sierpinskiExtreme p n i = u) mem_sierpinskiExtremeSet.symm

/-- Vertex carrier of the `s`-th component of $G_{n,p}$. -/
def sierpinskiCutComponentVertex (p n : ℕ) (s : Fin (n - 2) → Fin p) : Type :=
  if s ∈ sierpinskiExtremeSet p (n - 2) then (Fin 2 → Fin p) ⊕ Fin (p - 1)
  else (Fin 2 → Fin p) ⊕ Fin p

/-- Definitional expansion of `sierpinskiCutComponentVertex`. -/
theorem sierpinskiCutComponentVertex_def (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    sierpinskiCutComponentVertex p n s = if s ∈ sierpinskiExtremeSet p (n - 2) then
      (Fin 2 → Fin p) ⊕ Fin (p - 1) else (Fin 2 → Fin p) ⊕ Fin p := by rfl

/-- Carrier simplification of `sierpinskiCutComponentVertex` on extreme prefixes. -/
theorem sierpinskiCutComponentVertex_of_mem {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∈ sierpinskiExtremeSet p (n - 2)) :
    sierpinskiCutComponentVertex p n s = ((Fin 2 → Fin p) ⊕ Fin (p - 1)) := by
  simp [sierpinskiCutComponentVertex_def, hs]

/-- Carrier simplification of `sierpinskiCutComponentVertex` on non-extreme prefixes. -/
theorem sierpinskiCutComponentVertex_of_notMem {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∉ sierpinskiExtremeSet p (n - 2)) :
    sierpinskiCutComponentVertex p n s = ((Fin 2 → Fin p) ⊕ Fin p) := by
  simp [sierpinskiCutComponentVertex_def, hs]

/-- Finite-type instance on `sierpinskiCutComponentVertex p n s`. -/
instance instFintypeSierpinskiCutComponentVertex (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    Fintype (sierpinskiCutComponentVertex p n s) :=
  if hs : s ∈ sierpinskiExtremeSet p (n - 2) then
    Fintype.ofEquiv _ (Equiv.cast (sierpinskiCutComponentVertex_of_mem hs)).symm
  else Fintype.ofEquiv _ (Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs)).symm

/-- The `s`-th model component graph of $G_{n,p}$: $\Gamma_p^-$ on extreme `s`, else $\Gamma_p$. -/
def sierpinskiCutComponent (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    SimpleGraph (sierpinskiCutComponentVertex p n s) :=
  if hs : s ∈ sierpinskiExtremeSet p (n - 2) then
    (sierpinskiGammaMinus p).comap (Equiv.cast (sierpinskiCutComponentVertex_of_mem hs))
  else (sierpinskiGamma p).comap (Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs))

/-- Definitional expansion of `sierpinskiCutComponent`. -/
theorem sierpinskiCutComponent_def (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    sierpinskiCutComponent p n s = if hs : s ∈ sierpinskiExtremeSet p (n - 2) then
      (sierpinskiGammaMinus p).comap (Equiv.cast (sierpinskiCutComponentVertex_of_mem hs))
    else (sierpinskiGamma p).comap (Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs)) := by
  rfl

/-- Canonical isomorphism `sierpinskiCutComponent p n s ≃g sierpinskiGammaMinus p` (`s` extreme). -/
def sierpinskiCutComponentIsoOfMem {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∈ sierpinskiExtremeSet p (n - 2)) :
    sierpinskiCutComponent p n s ≃g sierpinskiGammaMinus p :=
  ⟨Equiv.cast (sierpinskiCutComponentVertex_of_mem hs), by simp [sierpinskiCutComponent_def, hs]⟩

/-- Canonical isomorphism `sierpinskiCutComponent p n s ≃g sierpinskiGamma p` on non-extreme `s`. -/
def sierpinskiCutComponentIsoOfNotMem {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∉ sierpinskiExtremeSet p (n - 2)) :
    sierpinskiCutComponent p n s ≃g sierpinskiGamma p :=
  ⟨Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs), by simp [sierpinskiCutComponent_def, hs]⟩

/-- Pre-dominated pendant set in `sierpinskiCutComponent p n s`. -/
def sierpinskiCutComponentPendants (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    Set (sierpinskiCutComponentVertex p n s) :=
  if hs : s ∈ sierpinskiExtremeSet p (n - 2) then
    Equiv.cast (sierpinskiCutComponentVertex_of_mem hs) ⁻¹' sierpinskiGammaMinusPendants p
  else Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs) ⁻¹' sierpinskiGammaPendants p

/-- Definitional expansion of `sierpinskiCutComponentPendants`. -/
theorem sierpinskiCutComponentPendants_def (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    sierpinskiCutComponentPendants p n s = if hs : s ∈ sierpinskiExtremeSet p (n - 2) then
      Equiv.cast (sierpinskiCutComponentVertex_of_mem hs) ⁻¹' sierpinskiGammaMinusPendants p
    else Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs) ⁻¹' sierpinskiGammaPendants p := by
  rfl

/-- `sierpinskiCutComponentIsoOfMem` maps component pendants onto $X_p^-$. -/
theorem sierpinskiCutComponentIsoOfMem_image_pendants {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∈ sierpinskiExtremeSet p (n - 2)) :
    sierpinskiCutComponentIsoOfMem hs '' sierpinskiCutComponentPendants p n s =
      sierpinskiGammaMinusPendants p := by
  simp only [sierpinskiCutComponentPendants_def, hs, ↓reduceDIte]
  exact Equiv.image_preimage (Equiv.cast (sierpinskiCutComponentVertex_of_mem hs)) _

/-- `sierpinskiCutComponentIsoOfNotMem` maps component pendants onto $X_p$. -/
theorem sierpinskiCutComponentIsoOfNotMem_image_pendants {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∉ sierpinskiExtremeSet p (n - 2)) :
    sierpinskiCutComponentIsoOfNotMem hs '' sierpinskiCutComponentPendants p n s =
      sierpinskiGammaPendants p := by
  simp only [sierpinskiCutComponentPendants_def, hs, ↓reduceDIte]
  exact Equiv.image_preimage (Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs)) _

/-- For $n \ge 3$, there are $p$ extreme prefixes `s : Fin (n - 2) → Fin p`. -/
theorem ncard_sierpinskiExtremeSet_sub_two {p n : ℕ} (hn : 3 ≤ n) :
    (sierpinskiExtremeSet p (n - 2)).ncard = p := ncard_sierpinskiExtremeSet (by omega)

/-- For $n \ge 3$, there are $p^{n-2} - p$ non-extreme prefixes `s : Fin (n - 2) → Fin p`. -/
theorem ncard_compl_sierpinskiExtremeSet_sub_two {p n : ℕ} (hn : 3 ≤ n) :
    (sierpinskiExtremeSet p (n - 2))ᶜ.ncard = p ^ (n - 2) - p := by
  rw [Set.ncard_compl, ncard_sierpinskiExtremeSet (by omega), Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end CutGraphDefs

/-! ### 2. Component Decomposition Isomorphism and Inter-$2$-Block Edge Count -/

section CutGraphIso

private abbrev RawCutFiber (p n : ℕ) (s : Fin (n - 2) → Fin p) : Type :=
  (Fin 2 → Fin p) ⊕ {i : Fin p // s ≠ sierpinskiExtreme p (n - 2) i}

private def rawCutFiberGraph (p n : ℕ) (s : Fin (n - 2) → Fin p) :
    SimpleGraph (RawCutFiber p n s) where
  Adj | Sum.inl u, Sum.inl v => ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj u v
      | Sum.inl u, Sum.inr i => u = sierpinskiExtreme p 2 i.1
      | Sum.inr i, Sum.inl u => u = sierpinskiExtreme p 2 i.1
      | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (u | i) (v | j) h <;> [exact h.symm; exact h; exact h; exact h]⟩
  loopless := ⟨by
    rintro (u | i) h
    exacts [((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).loopless.irrefl u h, h]⟩

private lemma sigma_raw_adj_inl_inl {p n : ℕ} {s₁ s₂ : Fin (n - 2) → Fin p}
    {t₁ t₂ : Fin 2 → Fin p} : (sigmaGraph (rawCutFiberGraph p n)).Adj
      ⟨s₁, Sum.inl t₁⟩ ⟨s₂, Sum.inl t₂⟩ ↔
      s₁ = s₂ ∧ ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph 2).Adj t₁ t₂ := by
  rw [sigmaGraph_adj_mk]; constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

private lemma sigma_raw_adj_inl_inr {p n : ℕ} {s₁ s₂ : Fin (n - 2) → Fin p} {t : Fin 2 → Fin p}
    {i : {i : Fin p // s₂ ≠ sierpinskiExtreme p (n - 2) i}} :
    (sigmaGraph (rawCutFiberGraph p n)).Adj ⟨s₁, Sum.inl t⟩ ⟨s₂, Sum.inr i⟩ ↔
      s₁ = s₂ ∧ t = sierpinskiExtreme p 2 i.1 := by
  rw [sigmaGraph_adj_mk]; constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

private lemma sigma_raw_adj_inr_inl {p n : ℕ} {s₁ s₂ : Fin (n - 2) → Fin p}
    {i : {i : Fin p // s₁ ≠ sierpinskiExtreme p (n - 2) i}} {t : Fin 2 → Fin p} :
    (sigmaGraph (rawCutFiberGraph p n)).Adj ⟨s₁, Sum.inr i⟩ ⟨s₂, Sum.inl t⟩ ↔
      s₁ = s₂ ∧ t = sierpinskiExtreme p 2 i.1 := by
  rw [sigmaGraph_adj_mk]; constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

private lemma sigma_raw_not_adj_inr_inr {p n : ℕ} {s₁ s₂ : Fin (n - 2) → Fin p}
    {i₁ : {i : Fin p // s₁ ≠ sierpinskiExtreme p (n - 2) i}}
    {i₂ : {i : Fin p // s₂ ≠ sierpinskiExtreme p (n - 2) i}} :
    ¬ (sigmaGraph (rawCutFiberGraph p n)).Adj ⟨s₁, Sum.inr i₁⟩ ⟨s₂, Sum.inr i₂⟩ := by
  rw [sigmaGraph_adj_mk]; rintro ⟨rfl, hf⟩; exact hf

private lemma dart_fst_suffix_eq_sierpinskiExtreme {p n : ℕ} (hk : 2 ≤ n)
    (d : {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
      s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n}) :
    sierpinskiSuffix hk d.1.fst = sierpinskiExtreme p 2 (sierpinskiSuffix hk d.1.fst 0) ∧
      sierpinskiPrefix hk d.1.fst ≠
        sierpinskiExtreme p (n - 2) (sierpinskiSuffix hk d.1.fst 0) := by
  obtain ⟨hadj, hne_pfx⟩ := (mk_mem_sierpinskiInterTwoBlockEdges_iff_sierpinskiPrefix_ne hk).mp d.2
  obtain ⟨h1, _⟩ := sierpinskiSuffix_mem_sierpinskiExtremeSet_of_adj_of_ne hne_pfx
    (mem_sierpinskiBlock.mpr rfl) (mem_sierpinskiBlock.mpr rfl) hadj
  obtain ⟨j, hj⟩ := mem_sierpinskiExtremeSet.mp h1
  have hj0 : j = sierpinskiSuffix hk d.1.fst 0 := by simpa using congr_fun hj 0
  have hsuf : sierpinskiSuffix hk d.1.fst =
      sierpinskiExtreme p 2 (sierpinskiSuffix hk d.1.fst 0) := hj0 ▸ hj.symm
  refine ⟨hsuf, fun hpfx ↦ hne_pfx ?_⟩
  have hjoin : sierpinskiJoin hk (sierpinskiPrefix hk d.1.fst)
      (sierpinskiExtreme p 2 (sierpinskiSuffix hk d.1.fst 0)) = d.1.fst := by
    rw [← hsuf, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]
  exact (mem_sierpinskiBlock.mp <| mem_sierpinskiBlock_of_adj_sierpinskiJoin_sierpinskiExtreme_of_eq
    (by decide : 1 ≤ 2) hk hpfx (hjoin.symm ▸ hadj)).symm

private lemma sigma_sym_ext {p n : ℕ} {s₁ s₂ : Fin (n - 2) → Fin p} (hs : s₁ = s₂)
    {i₁ : {i : Fin p // s₁ ≠ sierpinskiExtreme p (n - 2) i}}
    {i₂ : {i : Fin p // s₂ ≠ sierpinskiExtreme p (n - 2) i}} (hi : i₁.1 = i₂.1) :
    (⟨s₁, i₁⟩ : Σ s, {i : Fin p // s ≠ sierpinskiExtreme p (n - 2) i}) = ⟨s₂, i₂⟩ := by
  subst hs; exact congrArg (Sigma.mk s₁) (Subtype.ext hi)

private noncomputable def interTwoBlockDartEquiv {p n : ℕ} (hk : 2 ≤ n) :
    {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
        s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n} ≃
      Σ s : Fin (n - 2) → Fin p, {i : Fin p // s ≠ sierpinskiExtreme p (n - 2) i} where
  toFun d := ⟨sierpinskiPrefix hk d.1.fst,
    ⟨sierpinskiSuffix hk d.1.fst 0, (dart_fst_suffix_eq_sierpinskiExtreme hk d).2⟩⟩
  invFun := fun ⟨s, i⟩ ↦
    let hex := existsUnique_notMem_sierpinskiBlock_and_adj_sierpinskiJoin_sierpinskiExtreme
      (by decide : 1 ≤ 2) hk i.2
    let hv := Classical.choose_spec hex.exists
    ⟨⟨(sierpinskiJoin hk s (sierpinskiExtreme p 2 i.1), Classical.choose hex.exists), hv.2⟩,
      (mk_mem_sierpinskiInterTwoBlockEdges_iff_sierpinskiPrefix_ne hk).mpr ⟨hv.2, fun heq ↦
        hv.1 (mem_sierpinskiBlock.mpr ((sierpinskiPrefix_sierpinskiJoin hk s _ ▸ heq).symm))⟩⟩
  left_inv d := by
    obtain ⟨hsuf, hpfx_ne⟩ := dart_fst_suffix_eq_sierpinskiExtreme hk d
    have hu_eq : sierpinskiJoin hk (sierpinskiPrefix hk d.1.fst)
        (sierpinskiExtreme p 2 (sierpinskiSuffix hk d.1.fst 0)) = d.1.fst := by
      rw [← hsuf, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]
    obtain ⟨hadj_d, hne_pfx⟩ :=
      (mk_mem_sierpinskiInterTwoBlockEdges_iff_sierpinskiPrefix_ne hk).mp d.2
    let hex := existsUnique_notMem_sierpinskiBlock_and_adj_sierpinskiJoin_sierpinskiExtreme
      (by decide : 1 ≤ 2) hk hpfx_ne
    have hv_eq := hex.unique (Classical.choose_spec hex.exists)
      ⟨fun hm ↦ hne_pfx (mem_sierpinskiBlock.mp hm).symm, hu_eq.symm ▸ hadj_d⟩
    exact Subtype.ext (Dart.ext _ _ (Prod.ext hu_eq hv_eq))
  right_inv := fun ⟨s, i⟩ ↦
    sigma_sym_ext (sierpinskiPrefix_sierpinskiJoin hk s (sierpinskiExtreme p 2 i.1)) <| by
      change sierpinskiSuffix hk (sierpinskiJoin hk s (sierpinskiExtreme p 2 i.1)) 0 = i.1
      rw [sierpinskiSuffix_sierpinskiJoin, sierpinskiExtreme_apply]

private noncomputable def sierpinskiCutGraphEquivRawSigma {p n : ℕ} (hk : 2 ≤ n) :
    ((Fin n → Fin p) ⊕
      {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
        s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n}) ≃
      Σ s : Fin (n - 2) → Fin p, RawCutFiber p n s where
  toFun | Sum.inl u => ⟨sierpinskiPrefix hk u, Sum.inl (sierpinskiSuffix hk u)⟩
        | Sum.inr d => ⟨(interTwoBlockDartEquiv hk d).1, Sum.inr (interTwoBlockDartEquiv hk d).2⟩
  invFun | ⟨s, Sum.inl t⟩ => Sum.inl (sierpinskiJoin hk s t)
         | ⟨s, Sum.inr i⟩ => Sum.inr ((interTwoBlockDartEquiv hk).symm ⟨s, i⟩)
  left_inv | Sum.inl u => congrArg Sum.inl (sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk u)
           | Sum.inr d => congrArg Sum.inr ((interTwoBlockDartEquiv hk).left_inv d)
  right_inv
    | ⟨s, Sum.inl t⟩ => by
      dsimp only; rw [sierpinskiSuffix_sierpinskiJoin hk s t]
      exact congrArg (fun x ↦ (⟨x, Sum.inl t⟩ : Σ s', RawCutFiber p n s'))
        (sierpinskiPrefix_sierpinskiJoin hk s t)
    | ⟨s, Sum.inr i⟩ => by
      dsimp only; exact congrArg (fun q : Σ s', _ ↦ (⟨q.1, Sum.inr q.2⟩ : Σ s', RawCutFiber _ _ s'))
        ((interTwoBlockDartEquiv hk).right_inv ⟨s, i⟩)

private lemma sierpinskiCutGraphEquivRawSigma_inl {p n : ℕ} (hk : 2 ≤ n)
    (u : Fin n → Fin p) : sierpinskiCutGraphEquivRawSigma hk (Sum.inl u) =
      ⟨sierpinskiPrefix hk u, Sum.inl (sierpinskiSuffix hk u)⟩ := rfl

private lemma sierpinskiCutGraphEquivRawSigma_inr {p n : ℕ} (hk : 2 ≤ n)
    (d : {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
      s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n}) :
    sierpinskiCutGraphEquivRawSigma hk (Sum.inr d) = ⟨sierpinskiPrefix hk d.1.fst,
      Sum.inr ⟨sierpinskiSuffix hk d.1.fst 0, (dart_fst_suffix_eq_sierpinskiExtreme hk d).2⟩⟩ := rfl

private noncomputable def sierpinskiCutGraphIsoRawSigma {p n : ℕ} (hk : 2 ≤ n) :
    sierpinskiCutGraph p n ≃g sigmaGraph (rawCutFiberGraph p n) where
  toEquiv := sierpinskiCutGraphEquivRawSigma hk
  map_rel_iff' := by
    have hd_eq : ∀ (w : Fin n → Fin p)
        (d : {d : ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n).Dart //
          s(d.fst, d.snd) ∈ sierpinskiInterTwoBlockEdges p n}),
        (sierpinskiPrefix hk w = sierpinskiPrefix hk d.1.fst ∧
          sierpinskiSuffix hk w = sierpinskiExtreme p 2 (sierpinskiSuffix hk d.1.fst 0)) ↔
          w = d.1.fst := fun w d ↦ by
      obtain ⟨hsuf, _⟩ := dart_fst_suffix_eq_sierpinskiExtreme hk d
      refine ⟨fun ⟨hp, ht⟩ ↦ ?_, fun hw ↦ ⟨congrArg _ hw, hw ▸ hsuf⟩⟩
      calc w = sierpinskiJoin hk (sierpinskiPrefix hk w) (sierpinskiSuffix hk w) :=
            (sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk w).symm
        _ = sierpinskiJoin hk (sierpinskiPrefix hk d.1.fst) (sierpinskiSuffix hk d.1.fst) := by
            rw [hp, ht, ← hsuf]
        _ = d.1.fst := sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk d.1.fst
    rintro (u | d) (v | d')
    · simp only [sierpinskiCutGraphEquivRawSigma_inl, sigma_raw_adj_inl_inl,
        sierpinskiCutGraph_def, pendantCutEdgeSet_adj_inl_inl]
      rw [mk_mem_sierpinskiInterTwoBlockEdges_iff_sierpinskiPrefix_ne hk, not_and, not_not]
      refine ⟨fun ⟨hp, hadj2⟩ ↦ ⟨?_, fun _ ↦ hp⟩, fun ⟨hadj, himp⟩ ↦ ?_⟩
      · rw [← sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk u,
          ← sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix hk v, hp,
          sierpinskiGraph_top_adj_sierpinskiJoin_iff]; exact hadj2
      · have hp := himp hadj
        refine ⟨hp, (sierpinskiGraph_top_adj_sierpinskiJoin_iff hk (sierpinskiPrefix hk u)).mp ?_⟩
        rwa [hp, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix,
          ← hp, sierpinskiJoin_sierpinskiPrefix_sierpinskiSuffix]
    · simp only [sierpinskiCutGraphEquivRawSigma_inl, sierpinskiCutGraphEquivRawSigma_inr,
        sigma_raw_adj_inl_inr, sierpinskiCutGraph_def, pendantCutEdgeSet_adj_inl_inr]
      exact hd_eq u d'
    · simp only [sierpinskiCutGraphEquivRawSigma_inr, sierpinskiCutGraphEquivRawSigma_inl,
        sigma_raw_adj_inr_inl, sierpinskiCutGraph_def, pendantCutEdgeSet_adj_inr_inl]
      exact (and_congr_left' eq_comm).trans (hd_eq v d)
    · simp only [sierpinskiCutGraphEquivRawSigma_inr, sierpinskiCutGraph_def]
      exact iff_of_false sigma_raw_not_adj_inr_inr (not_pendantCutEdgeSet_adj_inr_inr _ _ _ _)

private def rawCutFiberIsoExtreme {p n : ℕ} (hp : 3 ≤ p) (hn : 3 ≤ n)
    {s : Fin (n - 2) → Fin p} (hs : s ∈ sierpinskiExtremeSet p (n - 2)) :
    rawCutFiberGraph p n s ≃g sierpinskiGammaMinus p := by
  let a : Fin p := s ⟨0, by omega⟩
  have hsa : s = sierpinskiExtreme p (n - 2) a := by
    obtain ⟨b, rfl⟩ := mem_sierpinskiExtremeSet.mp hs; simp [a, sierpinskiExtreme_apply]
  let last : Fin p := ⟨p - 1, by omega⟩
  let σ : Equiv.Perm (Fin p) := Equiv.swap a last
  have hne_iff : ∀ i : Fin p, s ≠ sierpinskiExtreme p (n - 2) i ↔ i ≠ a := fun i ↦ by
    rw [hsa]; exact ⟨fun h hia ↦ h (hia ▸ rfl),
      fun hia h ↦ hia (sierpinskiExtreme_injective (by omega : 1 ≤ n - 2) h).symm⟩
  have hσ_lt : ∀ i : Fin p, s ≠ sierpinskiExtreme p (n - 2) i → (σ i).1 < p - 1 := fun i hi ↦ by
    have hσ_ne : σ i ≠ last := fun heq ↦ (hne_iff i).mp hi <| σ.injective <| by
      simpa [σ, Equiv.swap_apply_left] using heq
    have hval_ne : (σ i).1 ≠ p - 1 := fun hv ↦ hσ_ne (Fin.ext hv)
    have hlt := (σ i).isLt; omega
  have hinv_ne : ∀ j : Fin (p - 1), s ≠ sierpinskiExtreme p (n - 2) (σ ⟨j.1, by omega⟩) :=
    fun j ↦ (hne_iff _).mpr fun heq ↦ by
      have hj_eq : (⟨j.1, by omega⟩ : Fin p) = last := σ.injective <| by
        simpa [σ, Equiv.swap_apply_left] using heq
      have hjv : j.1 = p - 1 := by simpa [last] using congr_arg Fin.val hj_eq
      omega
  have hext_iff : ∀ (u : Fin 2 → Fin p) (i : Fin p),
      sierpinskiGraphPermIso σ 2 u = sierpinskiExtreme p 2 ⟨(σ i).1, (σ i).isLt⟩ ↔
        u = sierpinskiExtreme p 2 i := fun u i ↦ by
    rw [show (⟨(σ i).1, (σ i).isLt⟩ : Fin p) = σ i from Fin.ext rfl,
      ← sierpinskiGraphPermIso_sierpinskiExtreme σ 2 i]
    exact (sierpinskiGraphPermIso σ 2).injective.eq_iff
  let eqvR : {i : Fin p // s ≠ sierpinskiExtreme p (n - 2) i} ≃ Fin (p - 1) :=
    { toFun := fun i ↦ ⟨(σ i.1).1, hσ_lt i.1 i.2⟩
      invFun := fun j ↦ ⟨σ ⟨j.1, by omega⟩, hinv_ne j⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [show (⟨(σ i).1, by omega⟩ : Fin p) = σ i from Fin.ext rfl]
        exact Equiv.swap_apply_self a last i
      right_inv := fun j ↦ by
        apply Fin.ext; dsimp only
        exact congr_arg Fin.val (Equiv.swap_apply_self a last (⟨j.1, by omega⟩ : Fin p)) }
  refine { toEquiv := (sierpinskiGraphPermIso σ 2).toEquiv.sumCongr eqvR, map_rel_iff' := ?_ }
  rintro (u | ⟨i, _⟩) (v | ⟨j, _⟩)
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, RelIso.coe_fn_toEquiv,
      sierpinskiGammaMinus_adj_inl_inl]
    exact (sierpinskiGraphPermIso σ 2).map_rel_iff
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, RelIso.coe_fn_toEquiv,
      sierpinskiGammaMinus_adj_inl_inr]
    exact hext_iff u j
  · simp only [Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, RelIso.coe_fn_toEquiv,
      sierpinskiGammaMinus_adj_inr_inl]
    exact hext_iff v i
  · simp only [Equiv.sumCongr_apply, Sum.map_inr]
    exact iff_of_false sierpinskiGammaMinus_adj_inr_inr id

private def rawCutFiberIsoNonExtreme {p n : ℕ} {s : Fin (n - 2) → Fin p}
    (hs : s ∉ sierpinskiExtremeSet p (n - 2)) : rawCutFiberGraph p n s ≃g sierpinskiGamma p where
  toFun | Sum.inl u => Sum.inl u | Sum.inr i => Sum.inr i.1
  invFun | Sum.inl u => Sum.inl u
         | Sum.inr i => Sum.inr ⟨i, fun h ↦ hs (mem_sierpinskiExtremeSet.mpr ⟨i, h.symm⟩)⟩
  left_inv | Sum.inl _ => rfl | Sum.inr ⟨_, _⟩ => rfl
  right_inv | Sum.inl _ => rfl | Sum.inr _ => rfl
  map_rel_iff' := by
    rintro (u | i) (v | j)
    · exact sierpinskiGamma_adj_inl_inl
    · exact sierpinskiGamma_adj_inl_inr
    · exact sierpinskiGamma_adj_inr_inl
    · exact iff_of_false sierpinskiGamma_adj_inr_inr id

private def rawCutFiberIsoComponent {p n : ℕ} (hp : 3 ≤ p) (hn : 3 ≤ n)
    (s : Fin (n - 2) → Fin p) : rawCutFiberGraph p n s ≃g sierpinskiCutComponent p n s :=
  if hs : s ∈ sierpinskiExtremeSet p (n - 2) then
    (rawCutFiberIsoExtreme hp hn hs).trans (sierpinskiCutComponentIsoOfMem hs).symm
  else (rawCutFiberIsoNonExtreme hs).trans (sierpinskiCutComponentIsoOfNotMem hs).symm

private lemma rawCutFiberIsoComponent_mem_pendants_iff {p n : ℕ} (hp : 3 ≤ p) (hn : 3 ≤ n)
    (s : Fin (n - 2) → Fin p) (x : RawCutFiber p n s) :
    rawCutFiberIsoComponent hp hn s x ∈ sierpinskiCutComponentPendants p n s ↔
      ∃ i, Sum.inr i = x := by
  by_cases hs : s ∈ sierpinskiExtremeSet p (n - 2)
  · simp only [rawCutFiberIsoComponent, sierpinskiCutComponentPendants_def, hs, ↓reduceDIte,
      RelIso.trans_apply, Set.mem_preimage]
    have hc : Equiv.cast (sierpinskiCutComponentVertex_of_mem hs)
        ((sierpinskiCutComponentIsoOfMem hs).symm (rawCutFiberIsoExtreme hp hn hs x)) =
        rawCutFiberIsoExtreme hp hn hs x :=
      (Equiv.cast (sierpinskiCutComponentVertex_of_mem hs)).apply_symm_apply _
    rw [hc]; rcases x with u | i <;> simp [rawCutFiberIsoExtreme]
  · simp only [rawCutFiberIsoComponent, sierpinskiCutComponentPendants_def, hs, ↓reduceDIte,
      RelIso.trans_apply, Set.mem_preimage]
    have hc : Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs)
        ((sierpinskiCutComponentIsoOfNotMem hs).symm (rawCutFiberIsoNonExtreme hs x)) =
        rawCutFiberIsoNonExtreme hs x :=
      (Equiv.cast (sierpinskiCutComponentVertex_of_notMem hs)).apply_symm_apply _
    rw [hc]; rcases x with u | i <;> simp [rawCutFiberIsoNonExtreme]

/-- Explicit graph isomorphism for $p \ge 3$ and $n \ge 3$ decomposing $G_{n,p}$
(`sierpinskiCutGraph p n`) into $p$ copies of $\Gamma_p^-$ on extreme prefixes and
$p^{n-2} - p$ copies of $\Gamma_p$ on non-extreme prefixes. -/
noncomputable def sierpinskiCutGraphIsoSigma {p n : ℕ} (hp : 3 ≤ p) (hn : 3 ≤ n) :
    sierpinskiCutGraph p n ≃g sigmaGraph (sierpinskiCutComponent p n) :=
  (sierpinskiCutGraphIsoRawSigma (by omega : 2 ≤ n)).trans
    (sigmaGraphCongrIso (Equiv.refl (Fin (n - 2) → Fin p)) (rawCutFiberIsoComponent hp hn))

/-- `sierpinskiCutGraphIsoSigma` maps `sierpinskiCutGraphPendants p n` onto the indexed union of
`sierpinskiCutComponentPendants`. -/
theorem sierpinskiCutGraphIsoSigma_image_pendants {p n : ℕ} (hp : 3 ≤ p) (hn : 3 ≤ n) :
    sierpinskiCutGraphIsoSigma hp hn '' sierpinskiCutGraphPendants p n =
      {x | x.2 ∈ sierpinskiCutComponentPendants p n x.1} := by
  let iso := sierpinskiCutGraphIsoSigma hp hn; have hk : 2 ≤ n := by omega
  have hmem : ∀ w, (iso w).2 ∈ sierpinskiCutComponentPendants p n (iso w).1 ↔
      w ∈ sierpinskiCutGraphPendants p n := by
    rintro (u | d)
    · change rawCutFiberIsoComponent hp hn (sierpinskiPrefix hk u)
        (Sum.inl (sierpinskiSuffix hk u)) ∈
        sierpinskiCutComponentPendants p n (sierpinskiPrefix hk u) ↔ _
      rw [rawCutFiberIsoComponent_mem_pendants_iff, sierpinskiCutGraphPendants_def]
      exact ⟨fun ⟨_, h⟩ ↦ (by cases h),
        fun h ↦ (inl_notMem_pendantCutEdgeSetPendants _ _ _ h).elim⟩
    · change rawCutFiberIsoComponent hp hn (sierpinskiPrefix hk d.1.fst)
        (Sum.inr ⟨sierpinskiSuffix hk d.1.fst 0, _⟩) ∈
        sierpinskiCutComponentPendants p n (sierpinskiPrefix hk d.1.fst) ↔ _
      rw [rawCutFiberIsoComponent_mem_pendants_iff, sierpinskiCutGraphPendants_def]
      exact ⟨fun _ ↦ inr_mem_pendantCutEdgeSetPendants _ _ d, fun _ ↦ ⟨_, rfl⟩⟩
  ext x; refine ⟨fun ⟨w, hw, heq⟩ ↦ heq ▸ (hmem w).mpr hw, fun hx ↦ ?_⟩
  let y := iso.symm x; have hxy : iso y = x := iso.apply_symm_apply x
  exact ⟨y, (hmem y).mp (by rw [hxy]; exact hx), hxy⟩

private lemma card_darts_eq_two_mul_ncard_edges {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (E : Set (Sym2 V)) [DecidablePred (· ∈ E)]
    (hE : E ⊆ G.edgeSet) : Fintype.card {d : G.Dart // s(d.fst, d.snd) ∈ E} = 2 * E.ncard := by
  classical
  let S : Finset G.Dart := Finset.univ.filter (fun d ↦ s(d.fst, d.snd) ∈ E)
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Dart.edge) (s := S) (t := E.toFinset)
    fun d hd ↦ Set.mem_toFinset.mpr (Finset.mem_filter.mp hd).2
  have hfib : ∀ e ∈ E.toFinset, (S.filter (fun d ↦ d.edge = e)).card = 2 := fun e he ↦ by
    have heE := Set.mem_toFinset.mp he
    have heq : S.filter (fun d ↦ d.edge = e) =
        Finset.univ.filter (fun d : G.Dart ↦ d.edge = e) := by
      ext d; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hd; change d.edge ∈ E; exact hd ▸ heE
    rw [heq]; exact G.dart_edge_fiber_card e (hE heE)
  rw [Fintype.card_subtype, hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
    mul_comm, Set.ncard_eq_toFinset_card']

/-- Exact inter-$2$-block edge count ($p \ge 1$, $n \ge 3$): $|E_2| = (p^{n-1} - p) / 2$. -/
theorem ncard_sierpinskiInterTwoBlockEdges_eq {p n : ℕ} (hp : 1 ≤ p) (hn : 3 ≤ n) :
    (sierpinskiInterTwoBlockEdges p n).ncard = (p ^ (n - 1) - p) / 2 := by
  have hdart2 := card_darts_eq_two_mul_ncard_edges ((⊤ : SimpleGraph (Fin p)).sierpinskiGraph n)
    (sierpinskiInterTwoBlockEdges p n) fun e ⟨u, v, h, heq, _, hlt, hne, hgt⟩ ↦ by
      subst heq; exact sierpinskiGraph_top_adj.mpr ⟨h, hlt, hne, hgt⟩
  let swapSigma : (Σ s : Fin (n - 2) → Fin p, {i : Fin p // s ≠ sierpinskiExtreme p (n - 2) i}) ≃
      Σ i : Fin p, {s : Fin (n - 2) → Fin p // s ≠ sierpinskiExtreme p (n - 2) i} :=
    ⟨fun ⟨s, i, h⟩ ↦ ⟨i, s, h⟩, fun ⟨i, s, h⟩ ↦ ⟨s, i, h⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hcardD := Fintype.card_congr
    ((interTwoBlockDartEquiv (p := p) (by omega : 2 ≤ n)).trans swapSigma)
  rw [hdart2, Fintype.card_sigma] at hcardD
  have hfib : ∀ i : Fin p, Fintype.card {s : Fin (n - 2) → Fin p //
      s ≠ sierpinskiExtreme p (n - 2) i} = p ^ (n - 2) - 1 := fun i ↦ by
    rw [Fintype.card_subtype_compl, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unique]
  simp only [hfib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hcardD
  have hpow1 : 1 ≤ p ^ (n - 2) := Nat.one_le_pow (n - 2) p hp
  have hmul : p * (p ^ (n - 2) - 1) = p ^ (n - 1) - p := by
    rw [Nat.mul_sub_one, show p * p ^ (n - 2) = p ^ (n - 1) by
      conv_rhs => rw [show n - 1 = (n - 2) + 1 by omega, pow_succ']]
  omega

/-- Concrete inter-$2$-block edge count on $S_3^4$: $|E_2| = 12$. -/
theorem ncard_sierpinskiInterTwoBlockEdges_three_four :
    (sierpinskiInterTwoBlockEdges 3 4).ncard = 12 := by
  simpa using ncard_sierpinskiInterTwoBlockEdges_eq (p := 3) (n := 4) (by decide) (by decide)

end CutGraphIso

end Papers.arxiv_2608_21225
