module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uzma Shafiq, Matthew England, AmirHosein
   Sadeghimanesh, Nayyar Zaidi, "Letting Homogeneity Entropy Select S-Pairs in Buchberger's
   Algorithm", arXiv:2606.07321 (v1), https://arxiv.org/abs/2606.07321. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.Groebner.BinomialReduction
public import Papers.arxiv_2606_07321.BuchbergerReduction
public import TauCeti.RingTheory.MvPolynomial.Groebner.SPolynomialCompletion

/-!
# Field-Normalized Completion and S-Pair Chain Coverage

Provides the completion and chain-telescope foundation used by
`Papers.arxiv_2606_07321.BuchbergerAlgorithm`:

1. **Field-normalized S-polynomial completion (`FieldSPolynomialStep`)**:
   one-step S-polynomial reduction and nonzero-remainder adjunction, embedding into
   `MonomialOrder.RemainderStep`, Noetherian well-foundedness (`wellFounded_fieldSPolynomialStep`),
   and finite-step completion (`buchberger_fieldSPolynomial_finite_completion`).
2. **S-pair chain coverage and the telescope bridge (`PairChainCovered`)**:
   connects pending queue pairs and Buchberger LCM representations (`HasFinLcmRepresentation`)
   below a monomial bound `L`, showing that empty-queue chain coverage (`PairChainInv`) implies
   `IsPaperGroebnerBasis` via `MonomialOrder.isGroebnerBasis_range_iff_hasFinLcmRepresentation`.

## Main declarations

- `Papers.arxiv_2606_07321.FieldSPolynomialStep`,
  `Papers.arxiv_2606_07321.wellFounded_fieldSPolynomialStep`,
  `Papers.arxiv_2606_07321.buchberger_finite_completion`,
  `Papers.arxiv_2606_07321.buchberger_fieldSPolynomial_finite_completion`
- `Papers.arxiv_2606_07321.PairChainCovered`, `Papers.arxiv_2606_07321.AllOutsideQCovered`,
  `Papers.arxiv_2606_07321.PairChainInv`,
  `Papers.arxiv_2606_07321.hasFinLcmRepresentation_of_pairChainCovered_nil`,
  `Papers.arxiv_2606_07321.isPaperGroebnerBasis_of_pairChainInv_nil`

## Source correspondence

Supports Subsection 2.1–2.2 of `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_07321

open MvPolynomial MonomialOrder
open scoped MonomialOrder

/-! ### 1. Field-normalized S-polynomial completion (`FieldSPolynomialStep`) -/

section FieldSPolynomialCompletion

variable {σ k : Type*} [Field k]

private lemma support_C_mul_eq {c : k} (hc : c ≠ 0) (p : MvPolynomial σ k) :
    (C c * p).support = p.support := by
  ext d; simp [mem_support_iff, coeff_C_mul, hc]

private lemma degree_C_mul_eq {c : k} (hc : c ≠ 0) (m : MonomialOrder σ)
    (p : MvPolynomial σ k) : m.degree (C c * p) = m.degree p := by
  simp only [MonomialOrder.degree, support_C_mul_eq hc p]

private lemma withBotDegree_C_mul_eq {c : k} (hc : c ≠ 0) (m : MonomialOrder σ)
    (p : MvPolynomial σ k) : m.withBotDegree (C c * p) = m.withBotDegree p := by
  simp only [MonomialOrder.withBotDegree, support_C_mul_eq hc p]

/-- Scaling an `IsRemainder` witness by a nonzero field constant preserves the remainder
relation. -/
theorem IsRemainder.C_mul (m : MonomialOrder σ) {p r : MvPolynomial σ k}
    {B : Set (MvPolynomial σ k)} {c : k} (hc : c ≠ 0) (h : m.IsRemainder p B r) :
    m.IsRemainder (C c * p) B (C c * r) := by
  obtain ⟨q, hpq, hdeg⟩ := h.exists_linearCombination
  refine m.isRemainder_iff.2 ⟨⟨c • q, ?_, fun b ↦ ?_⟩, ?_⟩
  · rw [LinearMap.map_smul_of_tower, smul_eq_C_mul, hpq, mul_add]
  · have hsupp : ((c • q) b).support = (q b).support := by
      rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_C_mul]; exact support_C_mul_eq hc (q b)
    have hqb : m.withBotDegree ((c • q) b) = m.withBotDegree (q b) := by
      simp only [MonomialOrder.withBotDegree, hsupp]
    rw [withBotDegree_C_mul_eq hc m p, hqb]; exact hdeg b
  · intro d hd b hb hb0; rw [support_C_mul_eq hc r] at hd
    exact h.not_degree_le hd hb hb0

/-- Every `fieldSPolynomial m f g` with `f, g ∈ F` lies in `Ideal.span F`. -/
theorem fieldSPolynomial_mem_span (m : MonomialOrder σ) {f g : MvPolynomial σ k}
    {F : Set (MvPolynomial σ k)} (hf : f ∈ F) (hg : g ∈ F) :
    fieldSPolynomial m f g ∈ Ideal.span F := by
  rcases eq_or_ne f 0 with rfl | hf0; · simp [zero_mem]
  rcases eq_or_ne g 0 with rfl | hg0; · simp [zero_mem]
  rw [fieldSPolynomial_of_ne_zero m hf0 hg0]
  exact sub_mem (Ideal.mul_mem_left _ _ (Ideal.subset_span hf))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span hg))

/-- One completion step of Buchberger's algorithm using `fieldSPolynomial`: adjoining a nonzero
remainder `r` of `fieldSPolynomial m g₁ g₂` modulo `G` to form `H = insert r G`. -/
def FieldSPolynomialStep (m : MonomialOrder σ) (H G : Finset (MvPolynomial σ k)) : Prop :=
  ∃ g₁ ∈ G, ∃ g₂ ∈ G, ∃ r : MvPolynomial σ k,
    m.IsRemainder (fieldSPolynomial m g₁ g₂) (G : Set (MvPolynomial σ k)) r ∧ r ≠ 0 ∧
      (H : Set (MvPolynomial σ k)) = insert r (G : Set (MvPolynomial σ k))

theorem fieldSPolynomialStep_def (m : MonomialOrder σ) (H G : Finset (MvPolynomial σ k)) :
    FieldSPolynomialStep m H G =
      (∃ g₁ ∈ G, ∃ g₂ ∈ G, ∃ r : MvPolynomial σ k,
        m.IsRemainder (fieldSPolynomial m g₁ g₂) (G : Set (MvPolynomial σ k)) r ∧ r ≠ 0 ∧
          (H : Set (MvPolynomial σ k)) = insert r (G : Set (MvPolynomial σ k))) := by
  unfold FieldSPolynomialStep; rfl

theorem FieldSPolynomialStep.of_isRemainder [DecidableEq (MvPolynomial σ k)]
    {m : MonomialOrder σ} {G : Finset (MvPolynomial σ k)} {g₁ g₂ r : MvPolynomial σ k}
    (hg₁ : g₁ ∈ G) (hg₂ : g₂ ∈ G)
    (h : m.IsRemainder (fieldSPolynomial m g₁ g₂) (G : Set (MvPolynomial σ k)) r) (hr : r ≠ 0) :
    FieldSPolynomialStep m (insert r G) G :=
  ⟨g₁, hg₁, g₂, hg₂, r, h, hr, by simp⟩

/-- Every `FieldSPolynomialStep` is a `MonomialOrder.RemainderStep`. -/
theorem FieldSPolynomialStep.toRemainderStep {m : MonomialOrder σ}
    {H G : Finset (MvPolynomial σ k)} (h : FieldSPolynomialStep m H G) : m.RemainderStep H G := by
  obtain ⟨g₁, hg₁, g₂, hg₂, r, hr, hr0, hH⟩ := h
  exact m.remainderStep_iff.2 ⟨fieldSPolynomial m g₁ g₂, r,
    fieldSPolynomial_mem_span m hg₁ hg₂, hr, hr0, hH⟩

theorem FieldSPolynomialStep.subset {m : MonomialOrder σ} {H G : Finset (MvPolynomial σ k)}
    (h : FieldSPolynomialStep m H G) : G ⊆ H := h.toRemainderStep.subset

theorem FieldSPolynomialStep.span_eq {m : MonomialOrder σ} {H G : Finset (MvPolynomial σ k)}
    (h : FieldSPolynomialStep m H G) :
    Ideal.span (H : Set (MvPolynomial σ k)) = Ideal.span (G : Set (MvPolynomial σ k)) :=
  h.toRemainderStep.span_eq

theorem FieldSPolynomialStep.span_leadingTerm_lt {m : MonomialOrder σ}
    {H G : Finset (MvPolynomial σ k)} (h : FieldSPolynomialStep m H G) :
    Ideal.span (m.leadingTerm '' (G : Set (MvPolynomial σ k))) <
      Ideal.span (m.leadingTerm '' (H : Set (MvPolynomial σ k))) :=
  h.toRemainderStep.span_leadingTerm_lt

/-- When `MvPolynomial σ k` is Noetherian (e.g. `[Finite σ]`), `FieldSPolynomialStep m` is
well-founded: only finitely many nonzero remainders can be adjoined. -/
theorem wellFounded_fieldSPolynomialStep (m : MonomialOrder σ)
    [IsNoetherianRing (MvPolynomial σ k)] :
    WellFounded (FieldSPolynomialStep (σ := σ) (k := k) m) :=
  Subrelation.wf (fun h ↦ h.toRemainderStep) (m.wellFounded_remainderStep)

/-- A finite generating set `G` is a Gröbner basis (`IsPaperGroebnerBasis`) iff no
`FieldSPolynomialStep` leaves `G`. -/
theorem isPaperGroebnerBasis_iff_no_fieldSPolynomialStep
    (m : MonomialOrder σ) (G : Finset (MvPolynomial σ k)) :
    IsPaperGroebnerBasis m (G : Set (MvPolynomial σ k)) ↔
      ∀ H : Finset (MvPolynomial σ k), ¬ FieldSPolynomialStep m H G := by
  classical
  rw [isPaperGroebnerBasis_iff_forall_isRemainder_fieldSPolynomial_zero]
  refine ⟨fun h H hstep ↦ ?_, fun h g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  · obtain ⟨g₁, hg₁, g₂, hg₂, r, hr, hr0, _⟩ := hstep
    have hgb := (isPaperGroebnerBasis_iff_isGroebnerBasis m _).2
      (m.isGroebnerBasis_span_of_isRemainder_sPolynomial_zero
        (fun _ _ hg ↦ m.isUnit_leadingCoeff.2 hg)
        (fun a ha b hb ↦ (isRemainder_fieldSPolynomial_zero_iff m a b _).1 (h a ha b hb)))
    exact hr0 (IsGroebnerBasis.eq_of_isRemainder ((isPaperGroebnerBasis_iff_isGroebnerBasis m _).1
      hgb) hr (h g₁ hg₁ g₂ hg₂))
  · obtain ⟨r, hr⟩ := m.exists_isRemainder (fun _ _ hb0 ↦ m.isUnit_leadingCoeff.2 hb0)
      (fieldSPolynomial m g₁ g₂)
    by_cases hr0 : r = 0
    · exact hr0 ▸ hr
    · exact absurd (FieldSPolynomialStep.of_isRemainder hg₁ hg₂ hr hr0) (h _)

/-- Finite-step completion of any finite set `G` to a Gröbner basis via `SPolynomialStep`. -/
theorem buchberger_finite_completion [Finite σ] (m : MonomialOrder σ)
    (G : Finset (MvPolynomial σ k)) :
    ∃ H : Finset (MvPolynomial σ k),
      Relation.ReflTransGen (m.SPolynomialStep (R := k)) H G ∧ G ⊆ H ∧
        IsPaperGroebnerBasis m (H : Set (MvPolynomial σ k)) ∧
        Ideal.span (H : Set (MvPolynomial σ k)) = Ideal.span (G : Set (MvPolynomial σ k)) := by
  obtain ⟨H, hrt, hsub, hgb⟩ := m.exists_sPolynomialStep_completion G
  have hsp := hgb.ideal_eq_span
  rw [hsp] at hgb
  exact ⟨H, hrt, hsub, (isPaperGroebnerBasis_iff_isGroebnerBasis m _).2 hgb, hsp.symm⟩

/-- Finite-step completion of any finite set `G` via `FieldSPolynomialStep`. -/
theorem buchberger_fieldSPolynomial_finite_completion [Finite σ]
    (m : MonomialOrder σ) (G : Finset (MvPolynomial σ k)) :
    ∃ H : Finset (MvPolynomial σ k),
      Relation.ReflTransGen (FieldSPolynomialStep m) H G ∧ G ⊆ H ∧
        IsPaperGroebnerBasis m (H : Set (MvPolynomial σ k)) ∧
        Ideal.span (H : Set (MvPolynomial σ k)) = Ideal.span (G : Set (MvPolynomial σ k)) := by
  refine (wellFounded_fieldSPolynomialStep m).induction
    (C := fun G ↦ ∃ H : Finset (MvPolynomial σ k),
      Relation.ReflTransGen (FieldSPolynomialStep m) H G ∧ G ⊆ H ∧
        IsPaperGroebnerBasis m (H : Set (MvPolynomial σ k)) ∧
        Ideal.span (H : Set (MvPolynomial σ k)) = Ideal.span (G : Set (MvPolynomial σ k)))
    G fun G ih ↦ ?_
  by_cases hno : ∀ H, ¬ FieldSPolynomialStep m H G
  · exact ⟨G, Relation.ReflTransGen.refl, Finset.Subset.rfl,
      (isPaperGroebnerBasis_iff_no_fieldSPolynomialStep m G).2 hno, rfl⟩
  · push Not at hno
    obtain ⟨G₁, hstep⟩ := hno
    obtain ⟨H, hrt, hsub, hgb, hspan⟩ := ih G₁ hstep
    exact ⟨H, Relation.ReflTransGen.tail hrt hstep, hstep.subset.trans hsub, hgb,
      hspan.trans hstep.span_eq⟩

end FieldSPolynomialCompletion

/-! ### 2. S-pair chain coverage and the telescope bridge to `HasFinLcmRepresentation` -/

section PairChainBridge

variable {σ k : Type*} [Field k]

private lemma getD_eq_getElem {α : Type*} (G : List α) (d : α) {i : ℕ} (hi : i < G.length) :
    G.getD i d = G[i] := by
  simp [List.getD, hi]

private lemma getElem_append_singleton_lt {α : Type*} (G : List α) (g : α) {i : ℕ}
    (hi : i < G.length) :
    (G ++ [g])[i]'(by simp [hi.trans (Nat.lt_succ_self G.length)]) = G[i] :=
  List.getElem_append_left hi

private lemma getD_append_left {α : Type*} (G : List α) (g d : α) {i : ℕ} (hi : i < G.length) :
    (G ++ [g]).getD i d = G.getD i d := by
  rw [getD_eq_getElem G d hi,
    getD_eq_getElem (G ++ [g]) d (by simp [hi.trans (Nat.lt_succ_self G.length)]),
    List.getElem_append_left hi]

private lemma range_getElem_eq_setOf {α : Type*} (G : List α) :
    Set.range (fun x : Fin G.length ↦ G[x]) = {a | a ∈ G} := by
  ext a; simp only [Set.mem_range, Set.mem_ofPred_eq, List.mem_iff_getElem]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨i, hi, ha⟩ ↦ ⟨⟨i, hi⟩, ha⟩⟩

/-- An S-pair `(i, j)` in basis list `G` is chain-covered below monomial exponent `L` relative to
queue `Q` if `i` and `j` are connected by a sequence of steps in `Q` or already satisfying
`HasFinLcmRepresentation` in `G`, all with pair LCM at most `L`. -/
inductive PairChainCovered (m : MonomialOrder σ) (G : List (MvPolynomial σ k))
    (Q : List (ℕ × ℕ)) (L : σ →₀ ℕ) : ℕ → ℕ → Prop
  | refl (i : ℕ) : PairChainCovered m G Q L i i
  | of_hasFinLcm {i j : ℕ} (hi : i < G.length) (hj : j < G.length)
      (hL : pairLcm m (G.getD i 0) (G.getD j 0) ≤ L)
      (hrep : m.HasFinLcmRepresentation (fun x : Fin G.length ↦ G[x]) ⟨i, hi⟩ ⟨j, hj⟩) :
      PairChainCovered m G Q L i j
  | of_queue {i j : ℕ} (hij : (i, j) ∈ Q) (hi : i < G.length) (hj : j < G.length)
      (hL : pairLcm m (G.getD i 0) (G.getD j 0) ≤ L) : PairChainCovered m G Q L i j
  | symm {i j : ℕ} : PairChainCovered m G Q L i j → PairChainCovered m G Q L j i
  | trans {i l j : ℕ} :
      PairChainCovered m G Q L i l → PairChainCovered m G Q L l j → PairChainCovered m G Q L i j

/-- Increasing the exponent bound `L` preserves `PairChainCovered`. -/
theorem PairChainCovered.mono_L {m : MonomialOrder σ} {G : List (MvPolynomial σ k)}
    {Q : List (ℕ × ℕ)} {L₁ L₂ : σ →₀ ℕ} {i j : ℕ} (hL : L₁ ≤ L₂)
    (h : PairChainCovered m G Q L₁ i j) : PairChainCovered m G Q L₂ i j := by
  induction h with
  | refl u => exact .refl u
  | of_hasFinLcm hi hj hL₁ hrep => exact .of_hasFinLcm hi hj (hL₁.trans hL) hrep
  | of_queue hij hi hj hL₁ => exact .of_queue hij hi hj (hL₁.trans hL)
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Replacing pending queue edges with edges in `Q₂` or already-resolved `HasFinLcmRepresentation`
pairs preserves `PairChainCovered`. -/
theorem PairChainCovered.replace_queue {m : MonomialOrder σ} {G : List (MvPolynomial σ k)}
    {Q₁ Q₂ : List (ℕ × ℕ)} {L : σ →₀ ℕ} {i j : ℕ}
    (hQ : ∀ a b (ha : a < G.length) (hb : b < G.length), (a, b) ∈ Q₁ →
      (a, b) ∈ Q₂ ∨ m.HasFinLcmRepresentation (fun x : Fin G.length ↦ G[x]) ⟨a, ha⟩ ⟨b, hb⟩)
    (h : PairChainCovered m G Q₁ L i j) : PairChainCovered m G Q₂ L i j := by
  induction h with
  | refl u => exact .refl u
  | of_hasFinLcm hi hj hL hrep => exact .of_hasFinLcm hi hj hL hrep
  | of_queue hab ha hb hL =>
    rcases hQ _ _ ha hb hab with hab₂ | hrep
    · exact .of_queue hab₂ ha hb hL
    · exact .of_hasFinLcm ha hb hL hrep
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Enlarging the candidate queue `Q₁ ⊆ Q₂` preserves `PairChainCovered`. -/
theorem PairChainCovered.mono_queue {m : MonomialOrder σ} {G : List (MvPolynomial σ k)}
    {Q₁ Q₂ : List (ℕ × ℕ)} {L : σ →₀ ℕ} {i j : ℕ} (hQ : ∀ p ∈ Q₁, p ∈ Q₂)
    (h : PairChainCovered m G Q₁ L i j) : PairChainCovered m G Q₂ L i j :=
  h.replace_queue fun a b _ _ hab ↦ Or.inl (hQ (a, b) hab)

private theorem hasFinLcmRepresentation_append_singleton {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {i j : ℕ}
    (hi : i < G.length) (hj : j < G.length)
    (hrep : m.HasFinLcmRepresentation (fun x : Fin G.length ↦ G[x]) ⟨i, hi⟩ ⟨j, hj⟩) :
    m.HasFinLcmRepresentation (fun x : Fin (G ++ [g]).length ↦ (G ++ [g])[x])
      ⟨i, by simp [hi.trans (Nat.lt_succ_self G.length)]⟩
      ⟨j, by simp [hj.trans (Nat.lt_succ_self G.length)]⟩ := by
  obtain ⟨c, hsum, hdeg⟩ := hrep
  dsimp only at hsum hdeg; simp only [Fin.getElem_fin] at hsum hdeg
  let e : Fin (G.length + 1) ≃ Fin (G ++ [g]).length := finCongr (by simp)
  let c' : Fin (G ++ [g]).length → MvPolynomial σ k :=
    fun x ↦ if hx : x.1 < G.length then c ⟨x.1, hx⟩ else 0
  refine ⟨c', ?_, fun l hl ↦ ?_⟩
  · have heq : (∑ l : Fin (G ++ [g]).length, c' l * (G ++ [g])[l.1]) =
        ∑ l : Fin (G.length + 1), c' (e l) * (G ++ [g])[(e l).1] :=
      (Equiv.sum_comp e fun l ↦ c' l * (G ++ [g])[l.1]).symm
    dsimp only; simp only [Fin.getElem_fin]
    rw [getElem_append_singleton_lt G g hi, getElem_append_singleton_lt G g hj, hsum, heq,
      Fin.sum_univ_castSucc]
    have hlast : c' (e (Fin.last G.length)) * (G ++ [g])[(e (Fin.last G.length)).1] = 0 := by
      have : ¬ (e (Fin.last G.length)).1 < G.length := by simp [e]
      simp [c', this]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hlG : (e l.castSucc).1 < G.length := l.2
    simp only [c', dite_eq_left hlG]
    rw [getElem_append_singleton_lt G g hlG]; rfl
  · by_cases hlG : l.1 < G.length
    · dsimp only at hl ⊢; simp only [c', dite_eq_left hlG, Fin.getElem_fin] at hl ⊢
      rw [getElem_append_singleton_lt G g hi, getElem_append_singleton_lt G g hj]
      rw [getElem_append_singleton_lt G g hlG] at hl ⊢
      exact hdeg ⟨l.1, hlG⟩ hl
    · simp [c', hlG] at hl

/-- Appending a new generator `g` to `G` preserves `PairChainCovered`. -/
theorem PairChainCovered.extend_basis {m : MonomialOrder σ} {G : List (MvPolynomial σ k)}
    {g : MvPolynomial σ k} {Q : List (ℕ × ℕ)} {L : σ →₀ ℕ} {i j : ℕ}
    (h : PairChainCovered m G Q L i j) : PairChainCovered m (G ++ [g]) Q L i j := by
  induction h with
  | refl u => exact .refl u
  | @of_hasFinLcm u v hu hv hL hrep =>
    have hu' : u < (G ++ [g]).length := by simp; omega
    have hv' : v < (G ++ [g]).length := by simp; omega
    refine .of_hasFinLcm hu' hv' ?_ (hasFinLcmRepresentation_append_singleton hu hv hrep)
    rwa [getD_append_left G g 0 hu, getD_append_left G g 0 hv]
  | @of_queue u v huv hu hv hL =>
    have hu' : u < (G ++ [g]).length := by simp; omega
    have hv' : v < (G ++ [g]).length := by simp; omega
    refine .of_queue huv hu' hv' ?_
    rwa [getD_append_left G g 0 hu, getD_append_left G g 0 hv]
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- Pairs with coprime leading monomials admit `HasFinLcmRepresentation`. -/
theorem hasFinLcmRepresentation_of_pairLcm_eq_add {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {i j : ℕ} (hi : i < G.length) (hj : j < G.length)
    (hcop : pairLcm m G[i] G[j] = m.degree G[i] + m.degree G[j]) :
    m.HasFinLcmRepresentation (fun x : Fin G.length ↦ G[x]) ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [hasFinLcmRepresentation_iff_hasLcmRepresentation]
  exact HasLcmRepresentation.of_isRemainder_sPolynomial_zero
    (isRemainder_sPolynomial_zero_of_pairLcm_eq_add_of_mem m ⟨⟨i, hi⟩, rfl⟩ ⟨⟨j, hj⟩, rfl⟩
      (fun hf ↦ m.isUnit_leadingCoeff.2 hf) (fun hg ↦ m.isUnit_leadingCoeff.2 hg) hcop)

/-- Pairs whose `fieldSPolynomial` reduces to `0` modulo `G` admit `HasFinLcmRepresentation`. -/
theorem hasFinLcmRepresentation_of_isRemainder_fieldSPolynomial_zero
    {m : MonomialOrder σ} {G : List (MvPolynomial σ k)} {i j : ℕ}
    (hi : i < G.length) (hj : j < G.length)
    (hrem : m.IsRemainder (fieldSPolynomial m G[i] G[j]) ({f | f ∈ G} : Set _) 0) :
    m.HasFinLcmRepresentation (fun x : Fin G.length ↦ G[x]) ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [hasFinLcmRepresentation_iff_hasLcmRepresentation]
  refine HasLcmRepresentation.of_isRemainder_sPolynomial_zero ?_
  rw [range_getElem_eq_setOf G]
  exact (isRemainder_fieldSPolynomial_zero_iff m G[i] G[j] _).1 hrem

/-- Pairs whose `fieldSPolynomial` reduces to `g` modulo `G` admit `HasFinLcmRepresentation`
inside the extended basis `G ++ [g]`. -/
theorem hasFinLcmRepresentation_of_isRemainder_append {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} {g : MvPolynomial σ k} {i j : ℕ}
    (hi : i < G.length) (hj : j < G.length)
    (hrem : m.IsRemainder (fieldSPolynomial m G[i] G[j]) ({f | f ∈ G} : Set _) g) :
    m.HasFinLcmRepresentation (fun x : Fin (G ++ [g]).length ↦ (G ++ [g])[x])
      ⟨i, by simp [hi.trans (Nat.lt_succ_self G.length)]⟩
      ⟨j, by simp [hj.trans (Nat.lt_succ_self G.length)]⟩ := by
  by_cases hS0 : m.sPolynomial G[i] G[j] = 0
  · refine ⟨0, ?_, by simp⟩
    dsimp only; simp only [Fin.getElem_fin]
    rw [getElem_append_singleton_lt G g hi, getElem_append_singleton_lt G g hj, hS0]; simp
  have hS0' : fieldSPolynomial m G[i] G[j] ≠ 0 := by rwa [ne_eq, fieldSPolynomial_eq_zero_iff]
  have hSlt : m.degree (fieldSPolynomial m G[i] G[j]) ≺[m] m.degree G[i] ⊔ m.degree G[j] := by
    rw [← pairLcm_def]; exact degree_fieldSPolynomial_lt_pairLcm m hS0'
  have hc₀ : m.leadingCoeff G[i] * m.leadingCoeff G[j] ≠ 0 := by
    have hfi : G[i] ≠ 0 := fun h0 ↦ hS0 (by simp [h0])
    have hfj : G[j] ≠ 0 := fun h0 ↦ hS0 (by simp [h0])
    exact mul_ne_zero (m.leadingCoeff_ne_zero_iff.2 hfi) (m.leadingCoeff_ne_zero_iff.2 hfj)
  obtain ⟨q₀, hsum₀, hdeg₀⟩ := hrem.exists_linearCombination
  let idx : ({f | f ∈ G} : Set (MvPolynomial σ k)) → Fin G.length :=
    fun b ↦ ⟨(List.mem_iff_getElem.1 b.2).choose, (List.mem_iff_getElem.1 b.2).choose_spec.1⟩
  have hidx_spec (b : ({f | f ∈ G} : Set (MvPolynomial σ k))) : G[idx b] = b.1 :=
    (List.mem_iff_getElem.1 b.2).choose_spec.2
  have hidx_inj : Function.Injective idx := fun b₁ b₂ heq ↦
    Subtype.ext (by rw [← hidx_spec b₁, heq, hidx_spec b₂])
  let q₁ : Fin G.length →₀ MvPolynomial σ k := q₀.mapDomain idx
  have hlin₁ : Finsupp.linearCombination _ (fun l : Fin G.length ↦ G[l]) q₁ =
      Finsupp.linearCombination _ (fun b : ({f | f ∈ G} : Set _) ↦ (b : MvPolynomial σ k)) q₀ := by
    rw [Finsupp.linearCombination_mapDomain]; congr 2; exact funext hidx_spec
  let e : Fin (G.length + 1) ≃ Fin (G ++ [g]).length := finCongr (by simp)
  let c : Fin (G ++ [g]).length → MvPolynomial σ k := fun x ↦
    if hx : x.1 < G.length then C (m.leadingCoeff G[i] * m.leadingCoeff G[j]) * q₁ ⟨x.1, hx⟩
    else C (m.leadingCoeff G[i] * m.leadingCoeff G[j])
  refine ⟨c, ?_, fun l hl ↦ ?_⟩
  · have hsum_list : (∑ l : Fin (G ++ [g]).length, c l * (G ++ [g])[l.1]) =
        ∑ l : Fin (G.length + 1), c (e l) * (G ++ [g])[(e l).1] :=
      (Equiv.sum_comp e fun l ↦ c l * (G ++ [g])[l.1]).symm
    dsimp only; simp only [Fin.getElem_fin]
    rw [getElem_append_singleton_lt G g hi, getElem_append_singleton_lt G g hj, hsum_list,
      Fin.sum_univ_castSucc]
    have hlast : c (e (Fin.last G.length)) * (G ++ [g])[(e (Fin.last G.length)).1] =
        C (m.leadingCoeff G[i] * m.leadingCoeff G[j]) * g := by
      have hnot : ¬ (e (Fin.last G.length)).1 < G.length := by simp [e]
      have heG : (e (Fin.last G.length)).1 = G.length := by simp [e]
      simp only [c, dite_eq_right hnot]
      congr 1; simp [heG]
    have hinit : (∑ l : Fin G.length, c (e l.castSucc) * (G ++ [g])[(e l.castSucc).1]) =
        C (m.leadingCoeff G[i] * m.leadingCoeff G[j]) *
          Finsupp.linearCombination _ (fun l : Fin G.length ↦ G[l]) q₁ := by
      have hlin_sum : Finsupp.linearCombination _ (fun l : Fin G.length ↦ G[l]) q₁ =
          ∑ l : Fin G.length, q₁ l * G[l] := by
        rw [Finsupp.linearCombination_apply]
        exact Finsupp.sum_fintype q₁ (fun l a ↦ a • G[l]) (fun _ ↦ zero_smul _ _)
      rw [hlin_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hlG : (e l.castSucc).1 < G.length := l.2
      simp only [c, dite_eq_left hlG, mul_assoc]
      have hidx_eq : (⟨(e l.castSucc).1, hlG⟩ : Fin G.length) = l := Fin.ext rfl
      rw [hidx_eq, getElem_append_singleton_lt G g hlG]; rfl
    rw [hinit, hlast, hlin₁, ← mul_add, ← hsum₀, ← sPolynomial_eq_C_mul_fieldSPolynomial]
  · dsimp only at hl ⊢; simp only [Fin.getElem_fin] at hl ⊢
    rw [getElem_append_singleton_lt G g hi, getElem_append_singleton_lt G g hj]
    by_cases hlG : l.1 < G.length
    · have hl_mul : c l * (G ++ [g])[l.1] =
          C (m.leadingCoeff G[i] * m.leadingCoeff G[j]) * (q₁ ⟨l.1, hlG⟩ * G[l.1]) := by
        simp only [c, dite_eq_left hlG]
        rw [getElem_append_singleton_lt G g hlG, mul_assoc]
      rw [hl_mul] at hl ⊢
      have hprod_ne : q₁ ⟨l.1, hlG⟩ * G[l.1] ≠ 0 := right_ne_zero_of_mul hl
      have hl_rng : (⟨l.1, hlG⟩ : Fin G.length) ∈ Set.range idx := by
        by_contra hnot
        have hq0 : q₁ ⟨l.1, hlG⟩ = 0 := Finsupp.mapDomain_of_notMem_range q₀ _ hnot
        exact hprod_ne (by simp [hq0])
      obtain ⟨b, hb⟩ := hl_rng
      have hqb_eq : q₁ ⟨l.1, hlG⟩ = q₀ b := hb ▸ Finsupp.mapDomain_apply_of_injective hidx_inj q₀ b
      have hGb_eq : G[l.1] = b.1 := by
        have := congrArg (fun x : Fin G.length ↦ G[x]) hb
        simpa [hidx_spec b] using this.symm
      rw [hqb_eq, hGb_eq] at hprod_ne ⊢
      have hle := (m.toWithBotSyn_withBotDegree_add_le_iff
        (right_ne_zero_of_mul hprod_ne) (left_ne_zero_of_mul hprod_ne) hS0').1 (hdeg₀ b)
      rw [degree_C_mul_eq hc₀]
      calc m.toSyn (m.degree (q₀ b * b.1))
          ≤ m.toSyn (m.degree (q₀ b) + m.degree b.1) := m.degree_mul_le
        _ = m.toSyn (m.degree b.1) + m.toSyn (m.degree (q₀ b)) := by rw [map_add, add_comm]
        _ ≤ m.toSyn (m.degree (fieldSPolynomial m G[i] G[j])) := hle
        _ < m.toSyn (m.degree G[i] ⊔ m.degree G[j]) := hSlt
    · have hl_len : l.1 = G.length := by
        have hlt : l.1 < G.length + 1 := by simpa using l.2
        omega
      have hlast : c l * (G ++ [g])[l.1] =
          C (m.leadingCoeff G[i] * m.leadingCoeff G[j]) * g := by
        simp only [c, dite_eq_right hlG]
        congr 1; simp [hl_len]
      rw [hlast, degree_C_mul_eq hc₀]
      exact (degree_le_of_isRemainder hrem).trans_lt hSlt

private def HasSubLcmSum (m : MonomialOrder σ) {n : ℕ} (f : Fin n → MvPolynomial σ k)
    (L : σ →₀ ℕ) (p : MvPolynomial σ k) : Prop :=
  ∃ c : Fin n → MvPolynomial σ k, p = ∑ l : Fin n, c l * f l ∧
    ∀ l : Fin n, c l * f l ≠ 0 → m.degree (c l * f l) ≺[m] L

private theorem hasSubLcmSum_zero (m : MonomialOrder σ) {n : ℕ} (f : Fin n → MvPolynomial σ k)
    (L : σ →₀ ℕ) : HasSubLcmSum m f L 0 := ⟨0, by simp, by simp⟩

private theorem hasSubLcmSum_neg {m : MonomialOrder σ} {n : ℕ} {f : Fin n → MvPolynomial σ k}
    {L : σ →₀ ℕ} {p : MvPolynomial σ k} (h : HasSubLcmSum m f L p) :
    HasSubLcmSum m f L (-p) := by
  obtain ⟨c, hp, hdeg⟩ := h
  refine ⟨-c, by simp [hp, Finset.sum_neg_distrib], fun l hl ↦ ?_⟩
  rw [Pi.neg_apply, neg_mul] at hl ⊢
  rw [m.degree_neg]; exact hdeg l (neg_ne_zero.1 hl)

private theorem hasSubLcmSum_add {m : MonomialOrder σ} {n : ℕ} {f : Fin n → MvPolynomial σ k}
    {L : σ →₀ ℕ} {p q : MvPolynomial σ k}
    (hp : HasSubLcmSum m f L p) (hq : HasSubLcmSum m f L q) :
    HasSubLcmSum m f L (p + q) := by
  obtain ⟨c₁, h₁, hdeg₁⟩ := hp
  obtain ⟨c₂, h₂, hdeg₂⟩ := hq
  refine ⟨c₁ + c₂, by simp [h₁, h₂, add_mul, Finset.sum_add_distrib], fun l hl ↦ ?_⟩
  rw [Pi.add_apply, add_mul] at hl ⊢
  by_cases h1 : c₁ l * f l = 0
  · rw [h1, zero_add] at hl ⊢; exact hdeg₂ l hl
  · by_cases h2 : c₂ l * f l = 0
    · rw [h2, add_zero] at hl ⊢; exact hdeg₁ l hl
    · exact m.degree_add_le.trans_lt (sup_lt_iff.mpr ⟨hdeg₁ l h1, hdeg₂ l h2⟩)

private theorem hasSubLcmSum_C_mul {m : MonomialOrder σ} {n : ℕ} {f : Fin n → MvPolynomial σ k}
    {L : σ →₀ ℕ} {p : MvPolynomial σ k} (r : k) (h : HasSubLcmSum m f L p) :
    HasSubLcmSum m f L (C r * p) := by
  by_cases hr : r = 0
  · subst hr; simp [hasSubLcmSum_zero]
  · obtain ⟨c, hp, hdeg⟩ := h
    refine ⟨fun l ↦ C r * c l, by simp [hp, Finset.mul_sum, mul_assoc], fun l hl ↦ ?_⟩
    rw [mul_assoc] at hl ⊢
    rw [degree_C_mul_eq hr]; exact hdeg l (right_ne_zero_of_mul hl)

private theorem hasSubLcmSum_monomial_mul {m : MonomialOrder σ} {n : ℕ}
    {f : Fin n → MvPolynomial σ k} {L₁ L₂ : σ →₀ ℕ} {p : MvPolynomial σ k}
    (hL : L₁ ≤ L₂) (h : HasSubLcmSum m f L₁ p) :
    HasSubLcmSum m f L₂ (monomial (L₂ - L₁) (1 : k) * p) := by
  obtain ⟨c, hp, hdeg⟩ := h
  refine ⟨fun l ↦ monomial (L₂ - L₁) (1 : k) * c l,
    by simp [hp, Finset.mul_sum, mul_assoc], fun l hl ↦ ?_⟩
  rw [mul_assoc] at hl ⊢
  have hcf : c l * f l ≠ 0 := right_ne_zero_of_mul hl
  calc m.toSyn (m.degree (monomial (L₂ - L₁) (1 : k) * (c l * f l)))
      ≤ m.toSyn ((L₂ - L₁) + m.degree (c l * f l)) := m.toSyn_degree_monomial_mul_le _ _ _
    _ = m.toSyn (L₂ - L₁) + m.toSyn (m.degree (c l * f l)) := map_add m.toSyn _ _
    _ < m.toSyn (L₂ - L₁) + m.toSyn L₁ := add_lt_add_right (hdeg l hcf) _
    _ = m.toSyn L₂ := by rw [← map_add, tsub_add_cancel_of_le hL]

private noncomputable def scaledShift (m : MonomialOrder σ) (G : List (MvPolynomial σ k))
    (L : σ →₀ ℕ) (i : ℕ) : MvPolynomial σ k :=
  monomial (L - m.degree (G.getD i 0)) (m.leadingCoeff (G.getD i 0))⁻¹ * G.getD i 0

private lemma scaledShift_sub_scaledShift {m : MonomialOrder σ} {G : List (MvPolynomial σ k)}
    {L : σ →₀ ℕ} {i j : ℕ} (hi : i < G.length) (hj : j < G.length)
    (hi0 : G[i] ≠ 0) (hj0 : G[j] ≠ 0) (hL : pairLcm m (G.getD i 0) (G.getD j 0) ≤ L) :
    scaledShift m G L i - scaledShift m G L j =
      monomial (L - pairLcm m (G.getD i 0) (G.getD j 0)) (1 : k) *
        fieldSPolynomial m (G.getD i 0) (G.getD j 0) := by
  rw [scaledShift, scaledShift, getD_eq_getElem G 0 hi, getD_eq_getElem G 0 hj]
  rw [getD_eq_getElem G 0 hi, getD_eq_getElem G 0 hj] at hL
  rw [fieldSPolynomial_of_ne_zero m hi0 hj0, mul_sub, ← mul_assoc, ← mul_assoc,
    monomial_mul_monomial, monomial_mul_monomial, one_mul, one_mul,
    tsub_add_tsub_cancel hL (degree_le_pairLcm_left m G[i] G[j]),
    tsub_add_tsub_cancel hL (degree_le_pairLcm_right m G[i] G[j])]

private theorem hasSubLcmSum_of_pairChainCovered_nil {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} (hG0 : ∀ f ∈ G, f ≠ 0) {L : σ →₀ ℕ} {i j : ℕ}
    (hcov : PairChainCovered m G [] L i j) :
    HasSubLcmSum m (fun x : Fin G.length ↦ G[x]) L (scaledShift m G L i - scaledShift m G L j) := by
  induction hcov with
  | refl u => simpa [sub_self] using hasSubLcmSum_zero m (fun x : Fin G.length ↦ G[x]) L
  | @of_hasFinLcm u v hu hv hL hrep =>
    have hu0 : G[u] ≠ 0 := hG0 G[u] (List.getElem_mem hu)
    have hv0 : G[v] ≠ 0 := hG0 G[v] (List.getElem_mem hv)
    rw [scaledShift_sub_scaledShift hu hv hu0 hv0 hL, getD_eq_getElem G 0 hu,
      getD_eq_getElem G 0 hv, fieldSPolynomial_eq_C_inv_mul_sPolynomial]
    obtain ⟨c, hsum, hdeg⟩ := hrep
    have hsub : HasSubLcmSum m (fun x : Fin G.length ↦ G[x]) (pairLcm m G[u] G[v])
        (m.sPolynomial G[u] G[v]) := ⟨c, hsum, fun l hl ↦ by rw [pairLcm_def]; exact hdeg l hl⟩
    rw [getD_eq_getElem G 0 hu, getD_eq_getElem G 0 hv] at hL
    exact hasSubLcmSum_monomial_mul hL (hasSubLcmSum_C_mul _ hsub)
  | of_queue hij => simp at hij
  | @symm u v _ ih =>
    have hneg : scaledShift m G L v - scaledShift m G L u =
        -(scaledShift m G L u - scaledShift m G L v) := by ring
    rw [hneg]; exact hasSubLcmSum_neg ih
  | @trans u w v _ _ ih₁ ih₂ =>
    have hadd : scaledShift m G L u - scaledShift m G L v =
        (scaledShift m G L u - scaledShift m G L w) +
          (scaledShift m G L w - scaledShift m G L v) := by ring
    rw [hadd]; exact hasSubLcmSum_add ih₁ ih₂

/-- If `∀ f ∈ G, f ≠ 0` and `(i, j)` is chain-covered at `pairLcm m (G.getD i 0) (G.getD j 0)`
relative to the empty queue `[]`, then `(i, j)` satisfies `MonomialOrder.HasFinLcmRepresentation`.
-/
theorem hasFinLcmRepresentation_of_pairChainCovered_nil {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} (hG0 : ∀ f ∈ G, f ≠ 0) {i j : ℕ}
    (hi : i < G.length) (hj : j < G.length)
    (hcov : PairChainCovered m G [] (pairLcm m (G.getD i 0) (G.getD j 0)) i j) :
    m.HasFinLcmRepresentation (fun x : Fin G.length ↦ G[x]) ⟨i, hi⟩ ⟨j, hj⟩ := by
  have hi0 : G[i] ≠ 0 := hG0 G[i] (List.getElem_mem hi)
  have hj0 : G[j] ≠ 0 := hG0 G[j] (List.getElem_mem hj)
  have hsub := hasSubLcmSum_of_pairChainCovered_nil hG0 hcov
  rw [scaledShift_sub_scaledShift hi hj hi0 hj0 le_rfl, tsub_self, monomial_zero', C_1, one_mul,
    getD_eq_getElem G 0 hi, getD_eq_getElem G 0 hj] at hsub
  have hS := hasSubLcmSum_C_mul (m.leadingCoeff G[i] * m.leadingCoeff G[j]) hsub
  rw [← sPolynomial_eq_C_mul_fieldSPolynomial] at hS
  obtain ⟨c, hsum, hdeg⟩ := hS
  exact ⟨c, hsum, fun l hl ↦ by rw [← pairLcm_def]; exact hdeg l hl⟩

/-- Queue-coverage invariant for `Naive_PairsUpdate` and `Basic_PairsUpdate`: every pair outside
the candidate queue `Q` is already chain-covered with respect to the empty queue `[]`. -/
def AllOutsideQCovered (m : MonomialOrder σ) (G : List (MvPolynomial σ k))
    (Q : List (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ, i < j → j < G.length → (i, j) ∉ Q → (j, i) ∉ Q →
    PairChainCovered m G [] (pairLcm m (G.getD i 0) (G.getD j 0)) i j

theorem allOutsideQCovered_def (m : MonomialOrder σ) (G : List (MvPolynomial σ k))
    (Q : List (ℕ × ℕ)) :
    AllOutsideQCovered m G Q =
      (∀ i j : ℕ, i < j → j < G.length → (i, j) ∉ Q → (j, i) ∉ Q →
        PairChainCovered m G [] (pairLcm m (G.getD i 0) (G.getD j 0)) i j) := by
  unfold AllOutsideQCovered; rfl

/-- Unified loop invariant for Algorithm 1 across all pair-update algorithms: every pair `i < j`
in `G` is chain-covered below `pairLcm m (G.getD i 0) (G.getD j 0)` relative to `Q`. -/
def PairChainInv (m : MonomialOrder σ) (G : List (MvPolynomial σ k)) (Q : List (ℕ × ℕ)) : Prop :=
  ∀ i j : ℕ, i < j → j < G.length →
    PairChainCovered m G Q (pairLcm m (G.getD i 0) (G.getD j 0)) i j

theorem pairChainInv_def (m : MonomialOrder σ) (G : List (MvPolynomial σ k))
    (Q : List (ℕ × ℕ)) :
    PairChainInv m G Q =
      (∀ i j : ℕ, i < j → j < G.length →
        PairChainCovered m G Q (pairLcm m (G.getD i 0) (G.getD j 0)) i j) := by
  unfold PairChainInv; rfl

theorem PairChainInv.of_allOutsideQCovered {m : MonomialOrder σ} {G : List (MvPolynomial σ k)}
    {Q : List (ℕ × ℕ)} (h : AllOutsideQCovered m G Q) : PairChainInv m G Q := by
  intro i j hij hj
  by_cases hmem : (i, j) ∈ Q
  · exact .of_queue hmem (hij.trans hj) hj le_rfl
  · by_cases hmem' : (j, i) ∈ Q
    · refine .symm (.of_queue hmem' hj (hij.trans hj) ?_)
      rw [pairLcm_comm]
    · exact (h i j hij hj hmem hmem').mono_queue fun _ hp ↦ by simp at hp

/-- **Soundness of empty-queue termination.** When `Q = []` and `∀ f ∈ G, f ≠ 0`, `PairChainInv`
yields `IsPaperGroebnerBasis m {f | f ∈ G}`. -/
theorem isPaperGroebnerBasis_of_pairChainInv_nil {m : MonomialOrder σ}
    {G : List (MvPolynomial σ k)} (hG0 : ∀ f ∈ G, f ≠ 0) (hInv : PairChainInv m G []) :
    IsPaperGroebnerBasis m ({f | f ∈ G} : Set (MvPolynomial σ k)) := by
  rw [isPaperGroebnerBasis_iff_isGroebnerBasis, ← range_getElem_eq_setOf G,
    isGroebnerBasis_range_iff_hasFinLcmRepresentation rfl]
  intro x y hxy
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hgt
  · exact hasFinLcmRepresentation_of_pairChainCovered_nil hG0 x.2 y.2 (hInv x.1 y.1 hlt y.2)
  · rw [hasFinLcmRepresentation_iff_hasLcmRepresentation]
    exact ((hasFinLcmRepresentation_iff_hasLcmRepresentation _ _ _ _).1
      (hasFinLcmRepresentation_of_pairChainCovered_nil hG0 y.2 x.2 (hInv y.1 x.1 hgt x.2))).symm

end PairChainBridge

end Papers.arxiv_2606_07321
