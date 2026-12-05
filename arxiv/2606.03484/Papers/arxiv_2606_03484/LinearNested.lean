module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim S. Lyon, Omar Y. A. A. Taher,
   "Optimizing Proof-Search via Linearization for Gödel-Löb Logic with Tree-Hypersequents",
   arXiv:2606.03484, https://arxiv.org/abs/2606.03484, DOI:
   https://doi.org/10.4204/EPTCS.454.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03484.Calculus
public import Papers.arxiv_2606_03484.ProofSearch

/-!
# Linear Nested Sequents and Mutual Translation with Line Tree Sequents

This module formalizes linear nested sequents (LNSs), their componentwise weakening preorder,
their direct relational Kripke semantics, and mutual syntactic and semantic translations with
line-shaped tree sequents (including round-trip identities and structural rule correspondences)
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_03484.insertFormula`: finite formula-set insertion without `[DecidableEq]`.
- `Papers.arxiv_2606_03484.LinearNestedSequent`: non-empty finite sequence
  $X_1 \vdash Y_1 \sslash \cdots \sslash X_n \vdash Y_n$ of formula-set components, with
  `LinearNestedSequent.IsWeakeningOf`, `LinearNestedSequent.SatisfiedAlong`,
  `LinearNestedSequent.IsValid`, and `LinearNestedSequent.isValid_init_iff`.
- `Papers.arxiv_2606_03484.LinearNestedSequent.toTreeSequent`,
  `Papers.arxiv_2606_03484.TreeSequent.lineWalk`,
  `Papers.arxiv_2606_03484.TreeSequent.toLNSOfList`,
  `Papers.arxiv_2606_03484.TreeSequent.toLNS`: mutual syntactic translations between LNSs and
  line tree sequents, round-trip identities `TreeSequent.toTreeSequent_toLNS` and
  `LinearNestedSequent.toLNS_toTreeSequent`, semantic equivalence
  `LinearNestedSequent.isValid_toTreeSequent_iff`, and structural translation lemmas for weakening,
  component insertions, and `extendBoxDB`.

## Source correspondence

- `sec-proof-search.tex` (paragraph "A Note on Linear Nested
  Sequents"): `LinearNestedSequent`, `TreeSequent.toLNS`,
  `LinearNestedSequent.toTreeSequent`, `TreeSequent.toTreeSequent_toLNS`,
  `LinearNestedSequent.toLNS_toTreeSequent`, and `LinearNestedSequent.isValid_toTreeSequent_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03484

section LinearNestedCarrier

universe u v w

variable {Atm : Type u} {Lab : Type v}

/-- Inserts a formula into a finite formula set without requiring `[DecidableEq Atm]`. -/
noncomputable def insertFormula (φ : Formula Atm) (X : Finset (Formula Atm)) :
    Finset (Formula Atm) := by
  classical exact insert φ X

@[simp, grind =] theorem mem_insertFormula_iff {φ ψ : Formula Atm} {X : Finset (Formula Atm)} :
    ψ ∈ insertFormula φ X ↔ ψ = φ ∨ ψ ∈ X := by
  classical change ψ ∈ insert φ X ↔ _; simp

theorem mem_insertFormula_self (φ : Formula Atm) (X : Finset (Formula Atm)) :
    φ ∈ insertFormula φ X := mem_insertFormula_iff.mpr (Or.inl rfl)

theorem subset_insertFormula (φ : Formula Atm) (X : Finset (Formula Atm)) :
    X ⊆ insertFormula φ X := fun _ h ↦ mem_insertFormula_iff.mpr (Or.inr h)

theorem insertFormula_mono {φ : Formula Atm} {X Y : Finset (Formula Atm)} (h : X ⊆ Y) :
    insertFormula φ X ⊆ insertFormula φ Y := fun _ hp ↦
  (mem_insertFormula_iff.mp hp).elim (fun h ↦ h ▸ mem_insertFormula_self φ Y)
    (fun hm ↦ subset_insertFormula φ Y (h hm))

/-- Linear nested sequent $\mathcal{G} = X_1 \vdash Y_1 \sslash \cdots \sslash X_n \vdash Y_n$
with $n \ge 1$ finite-set sequent components. -/
@[ext]
structure LinearNestedSequent (Atm : Type u) : Type u where
  /-- Prefix components $X_1 \vdash Y_1 \sslash \cdots \sslash X_{n-1} \vdash Y_{n-1}$. -/
  prefixComps : List (Finset (Formula Atm) × Finset (Formula Atm))
  /-- Antecedent $X_n$ of the active rightmost component. -/
  lastAnt : Finset (Formula Atm)
  /-- Consequent $Y_n$ of the active rightmost component. -/
  lastCon : Finset (Formula Atm)

namespace LinearNestedSequent

/-- Full ordered list $[(X_1, Y_1), \dots, (X_n, Y_n)]$ of components. -/
@[expose] def toList (G : LinearNestedSequent Atm) :
    List (Finset (Formula Atm) × Finset (Formula Atm)) :=
  G.prefixComps ++ [(G.lastAnt, G.lastCon)]

lemma toList_def (G : LinearNestedSequent Atm) :
    G.toList = G.prefixComps ++ [(G.lastAnt, G.lastCon)] := by rfl

/-- Number of components $n \ge 1$ in a linear nested sequent. -/
@[expose] def length (G : LinearNestedSequent Atm) : ℕ := G.prefixComps.length + 1

lemma length_def (G : LinearNestedSequent Atm) : G.length = G.prefixComps.length + 1 := by rfl

@[simp] theorem length_toList (G : LinearNestedSequent Atm) : G.toList.length = G.length := by
  simp [toList, length]
theorem length_pos (G : LinearNestedSequent Atm) : 0 < G.length := by simp [length]
theorem toList_ne_nil (G : LinearNestedSequent Atm) : G.toList ≠ [] := by simp [toList]

/-- Single-component linear nested sequent $X \vdash Y$. -/
@[expose] def singleton (X Y : Finset (Formula Atm)) : LinearNestedSequent Atm := ⟨[], X, Y⟩

/-- Initial linear nested sequent $\vdash \varphi$. -/
@[expose] def init (φ : Formula Atm) : LinearNestedSequent Atm := singleton ∅ {φ}

@[simp] theorem prefixComps_init (φ : Formula Atm) : (init φ).prefixComps = [] := by rfl
@[simp] theorem lastAnt_init (φ : Formula Atm) : (init φ).lastAnt = ∅ := by rfl
@[simp] theorem lastCon_init (φ : Formula Atm) : (init φ).lastCon = {φ} := by rfl
@[simp] theorem length_init (φ : Formula Atm) : (init φ).length = 1 := by rfl

/-- Extends $\mathcal{G}$ on the right by a new component $Z \vdash W$, yielding
$\mathcal{G} \sslash Z \vdash W$. -/
@[expose] def snoc (G : LinearNestedSequent Atm) (Z W : Finset (Formula Atm)) :
    LinearNestedSequent Atm := ⟨G.toList, Z, W⟩

@[simp] theorem prefixComps_snoc (G : LinearNestedSequent Atm) (Z W : Finset (Formula Atm)) :
    (G.snoc Z W).prefixComps = G.toList := by rfl
@[simp] theorem lastAnt_snoc (G : LinearNestedSequent Atm) (Z W : Finset (Formula Atm)) :
    (G.snoc Z W).lastAnt = Z := by rfl
@[simp] theorem lastCon_snoc (G : LinearNestedSequent Atm) (Z W : Finset (Formula Atm)) :
    (G.snoc Z W).lastCon = W := by rfl
@[simp] theorem length_snoc (G : LinearNestedSequent Atm) (Z W : Finset (Formula Atm)) :
    (G.snoc Z W).length = G.length + 1 := by simp [length, snoc]

/-- Non-emptiness predicate on the active rightmost component $X_n \cup Y_n \ne \emptyset$. -/
@[expose] def HasNonemptyLast (G : LinearNestedSequent Atm) : Prop :=
  G.lastAnt.Nonempty ∨ G.lastCon.Nonempty

/-- Componentwise inclusion $\mathcal{G}_1 \subseteq \mathcal{G}_2$ preserving component count. -/
@[expose] def IsWeakeningOf (G₁ G₂ : LinearNestedSequent Atm) : Prop :=
  List.Forall₂ (fun a b ↦ a.1 ⊆ b.1 ∧ a.2 ⊆ b.2) G₁.prefixComps G₂.prefixComps ∧
    G₁.lastAnt ⊆ G₂.lastAnt ∧ G₁.lastCon ⊆ G₂.lastCon

theorem IsWeakeningOf.refl (G : LinearNestedSequent Atm) : G.IsWeakeningOf G :=
  ⟨List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ ↦ ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩⟩,
    Finset.Subset.refl _, Finset.Subset.refl _⟩

theorem IsWeakeningOf.trans {G₁ G₂ G₃ : LinearNestedSequent Atm} (h₁ : G₁.IsWeakeningOf G₂)
    (h₂ : G₂.IsWeakeningOf G₃) : G₁.IsWeakeningOf G₃ := by
  refine ⟨?_, h₁.2.1.trans h₂.2.1, h₁.2.2.trans h₂.2.2⟩
  obtain ⟨hl₁, hg₁⟩ := List.forall₂_iff_get.mp h₁.1
  obtain ⟨hl₂, hg₂⟩ := List.forall₂_iff_get.mp h₂.1
  refine List.forall₂_iff_get.mpr ⟨hl₁.trans hl₂, fun i hi₁ hi₃ ↦ ?_⟩
  have hi₂ : i < G₂.prefixComps.length := hl₁ ▸ hi₁
  exact ⟨(hg₁ i hi₁ hi₂).1.trans (hg₂ i hi₂ hi₃).1, (hg₁ i hi₁ hi₂).2.trans (hg₂ i hi₂ hi₃).2⟩

theorem IsWeakeningOf.length_eq {G₁ G₂ : LinearNestedSequent Atm} (h : G₁.IsWeakeningOf G₂) :
    G₁.length = G₂.length := by simp [length, h.1.length_eq]

theorem IsWeakeningOf.snoc {G₁ G₂ : LinearNestedSequent Atm} (h : G₁.IsWeakeningOf G₂)
    {Z₁ Z₂ W₁ W₂ : Finset (Formula Atm)} (hZ : Z₁ ⊆ Z₂) (hW : W₁ ⊆ W₂) :
    (G₁.snoc Z₁ W₁).IsWeakeningOf (G₂.snoc Z₂ W₂) := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp h.1
  refine ⟨List.forall₂_iff_get.mpr ⟨by simp [toList, hl], fun i hi₁ _ ↦ ?_⟩, hZ, hW⟩
  simp only [List.get_eq_getElem, prefixComps_snoc, toList]
  have hi₁' : i < G₁.prefixComps.length + 1 := by simpa [prefixComps_snoc, toList] using hi₁
  by_cases hi : i < G₁.prefixComps.length
  · rw [List.getElem_append_left hi, List.getElem_append_left (hl ▸ hi)]; exact hg i hi (hl ▸ hi)
  · have hi_eq₁ : i = G₁.prefixComps.length := by omega
    subst hi_eq₁; simp [hl, h.2.1, h.2.2]

theorem IsWeakeningOf.of_snoc {G₁ G₂ : LinearNestedSequent Atm}
    {Z₁ Z₂ W₁ W₂ : Finset (Formula Atm)}
    (h : (G₁.snoc Z₁ W₁).IsWeakeningOf (G₂.snoc Z₂ W₂)) :
    G₁.IsWeakeningOf G₂ ∧ Z₁ ⊆ Z₂ ∧ W₁ ⊆ W₂ := by
  obtain ⟨hl, hg⟩ := List.forall₂_iff_get.mp h.1
  simp only [prefixComps_snoc, toList, List.length_append, List.length_singleton] at hl
  have hlen : G₁.prefixComps.length = G₂.prefixComps.length := by omega
  have hpre : List.Forall₂ (fun a b : Finset (Formula Atm) × Finset (Formula Atm) ↦
      a.1 ⊆ b.1 ∧ a.2 ⊆ b.2) G₁.prefixComps G₂.prefixComps :=
    List.forall₂_iff_get.mpr ⟨hlen, fun i hi₁ hi₂ ↦ by
      simpa [List.get_eq_getElem, prefixComps_snoc, toList, List.getElem_append_left, hi₁,
        hi₂] using hg i (by simp [toList]; omega) (by simp [toList]; omega)⟩
  have hlast : G₁.lastAnt ⊆ G₂.lastAnt ∧ G₁.lastCon ⊆ G₂.lastCon := by
    simpa [List.get_eq_getElem, prefixComps_snoc, toList, hlen] using
      hg G₁.prefixComps.length (by simp [toList]) (by simp [toList, hlen])
  exact ⟨⟨hpre, hlast.1, hlast.2⟩, h.2.1, h.2.2⟩

/-- Satisfaction of a linear nested sequent $\mathcal{G}$ along a world chain
$w_1 \mathbf{R} \dots \mathbf{R} w_n$ in a `GLModel`. -/
def SatisfiedAlong (G : LinearNestedSequent Atm) (M : GLModel.{u, w} Atm)
    (ws : List M.World) : Prop :=
  List.Forall₂ (fun w c ↦ ∀ φ ∈ c.1, M.Satisfies w φ) ws G.toList →
    ∃ p ∈ ws.zip G.toList, ∃ ψ ∈ p.2.2, M.Satisfies p.1 ψ

/-- Semantic validity of a linear nested sequent across all `GLModel`s in universe $0$ and
accessible world chains $w_1 \mathbf{R} \dots \mathbf{R} w_n$. -/
def IsValid (G : LinearNestedSequent Atm) : Prop :=
  ∀ (M : GLModel.{u, 0} Atm) (ws : List M.World),
    ws.length = G.length → List.IsChain (fun a b ↦ (a, b) ∈ M.rel) ws → G.SatisfiedAlong M ws

theorem isValid_init_iff (φ : Formula Atm) : (init φ).IsValid ↔ φ.IsValid := by
  refine ⟨fun h M w ↦ ?_, fun h M ws hlen _ _ ↦ ?_⟩
  · obtain ⟨p, hp, ψ, hψ, hsat⟩ := h M [w] rfl (by simp)
      (List.forall₂_cons.mpr ⟨fun _ hm ↦ by simp at hm, .nil⟩)
    have hpeq : p = (w, (∅, {φ})) := by simpa [init, singleton, toList] using hp
    subst hpeq; rw [Finset.mem_singleton] at hψ; rwa [hψ] at hsat
  · rcases ws with _ | ⟨w, _ | _⟩
    · simp [init, singleton, length] at hlen
    · exact ⟨(w, (∅, {φ})), by simp [init, singleton, toList], φ,
        Finset.mem_singleton_self φ, h M w⟩
    · simp [init, singleton, length] at hlen

end LinearNestedSequent
end LinearNestedCarrier

section MutualTranslation

universe u v w
variable {Atm : Type u} {Lab : Type v}

private noncomputable def collectSide (side : Finset (Formula Atm) × Finset (Formula Atm) →
    Finset (Formula Atm)) :
    List Lab → List (Finset (Formula Atm) × Finset (Formula Atm)) → Finset (Lab × Formula Atm)
  | x :: xs, c :: cs => by classical exact (side c).image (x, ·) ∪ collectSide side xs cs
  | _, _ => ∅

private lemma mem_collectSide_iff (side : Finset (Formula Atm) × Finset (Formula Atm) →
    Finset (Formula Atm)) :
    ∀ {xs : List Lab} {cs : List (Finset (Formula Atm) × Finset (Formula Atm))}
      (hlen : xs.length = cs.length) {z : Lab} {φ : Formula Atm},
      (z, φ) ∈ collectSide side xs cs ↔
        ∃ (i : ℕ) (hi : i < xs.length), xs[i] = z ∧ φ ∈ side (cs[i]'(hlen ▸ hi))
  | [], [], _, _, _ => by simp [collectSide]
  | x :: xs, c :: cs, hlen, z, φ => by
      classical
      have hlen' : xs.length = cs.length := by simpa using hlen
      change (z, φ) ∈ (side c).image (x, ·) ∪ collectSide side xs cs ↔ _
      rw [Finset.mem_union, Finset.mem_image, mem_collectSide_iff side hlen']
      refine ⟨?_, ?_⟩
      · rintro (⟨ψ, hψ, heq⟩ | ⟨i, hi, hxi, hφ⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact ⟨0, by simp, rfl, hψ⟩
        · exact ⟨i + 1, by simp [hi], hxi, hφ⟩
      · rintro ⟨_ | j, hi, hxi, hφ⟩
        · simp only [List.getElem_cons_zero] at hxi hφ; exact Or.inl ⟨φ, hφ, Prod.ext hxi rfl⟩
        · simp only [List.getElem_cons_succ] at hxi hφ; exact Or.inr ⟨j, by simpa using hi, hxi, hφ⟩

private lemma mem_of_mem_collectSide {side : Finset (Formula Atm) × Finset (Formula Atm) →
    Finset (Formula Atm)} {xs : List Lab}
    {cs : List (Finset (Formula Atm) × Finset (Formula Atm))} (hlen : xs.length = cs.length)
    {z : Lab} {φ : Formula Atm} (h : (z, φ) ∈ collectSide side xs cs) : z ∈ xs := by
  obtain ⟨i, hi, rfl, _⟩ := (mem_collectSide_iff side hlen).mp h; exact List.getElem_mem hi

private lemma idxOf_getElem_of_nodup [DecidableEq Lab] {xs : List Lab} (hnd : xs.Nodup)
    (i : ℕ) (hi : i < xs.length) : xs.idxOf (xs[i]'hi) = i :=
  congrArg Fin.val (hnd.get_inj_iff.mp (List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (List.getElem_mem hi))))

private lemma collectSide_snoc (side : Finset (Formula Atm) × Finset (Formula Atm) →
    Finset (Formula Atm)) {xs : List Lab}
    {cs : List (Finset (Formula Atm) × Finset (Formula Atm))}
    (hlen : xs.length = cs.length) (y : Lab) (c : Finset (Formula Atm) × Finset (Formula Atm))
    {z : Lab} {φ : Formula Atm} :
    (z, φ) ∈ collectSide side (xs ++ [y]) (cs ++ [c]) ↔
      (z, φ) ∈ collectSide side xs cs ∨ (z = y ∧ φ ∈ side c) := by
  have hlen' : (xs ++ [y]).length = (cs ++ [c]).length := by simp [hlen]
  rw [mem_collectSide_iff side hlen', mem_collectSide_iff side hlen]
  refine ⟨fun ⟨i, hi, hxi, hφ⟩ ↦ ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < xs.length
    · exact Or.inl ⟨i, hlt, by rwa [List.getElem_append_left hlt] at hxi,
        by rwa [List.getElem_append_left (hlen ▸ hlt)] at hφ⟩
    · have hieq : i = xs.length := by omega
      subst hieq; have hce : cs.length = xs.length := hlen.symm
      exact Or.inr ⟨by simpa using hxi.symm, by simpa [hce] using hφ⟩
  · rintro (⟨i, hi, hxi, hφ⟩ | ⟨rfl, hφ⟩)
    · exact ⟨i, by simp; omega, by simpa [List.getElem_append_left hi] using hxi,
        by simpa [List.getElem_append_left (hlen ▸ hi)] using hφ⟩
    · have hce : cs.length = xs.length := hlen.symm
      exact ⟨xs.length, by simp, by simp, by simpa [hce] using hφ⟩

private lemma lineEdges_append_singleton :
    ∀ {xs : List Lab} (hne : xs ≠ []) (y : Lab),
      lineEdges (xs ++ [y]) = insertEdge (xs.getLast hne) y (lineEdges xs)
  | [], hne, _ => False.elim (hne rfl)
  | [_], _, y => by ext e; simp [insertEdge]
  | x :: z :: rest, _, y => by
      have ih := lineEdges_append_singleton (xs := z :: rest) (List.cons_ne_nil _ _) y
      ext e; change e ∈ lineEdges (x :: z :: (rest ++ [y])) ↔ _
      rw [mem_lineEdges_cons_cons, show (z :: rest) ++ [y] = z :: (rest ++ [y]) from rfl] at *
      rw [ih, mem_insertEdge_iff, mem_insertEdge_iff, mem_lineEdges_cons_cons,
        List.getLast_cons (List.cons_ne_nil z rest)]; tauto

private lemma mem_lineEdges_iff_idx [DecidableEq Lab] :
    ∀ {xs : List Lab} (_hnd : xs.Nodup) {a b : Lab},
      (a, b) ∈ lineEdges xs ↔ a ∈ xs ∧ b ∈ xs ∧ xs.idxOf b = xs.idxOf a + 1
  | [], _, _, _ => by simp
  | [_], _, a, b => by
      simp only [lineEdges_singleton, Finset.notMem_empty, List.mem_singleton, false_iff, not_and]
      rintro rfl rfl; omega
  | x :: y :: rest, hnd, a, b => by
      have hnd' : (y :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have hx_not : x ∉ y :: rest := (List.nodup_cons.mp hnd).1
      rw [mem_lineEdges_cons_cons, mem_lineEdges_iff_idx hnd']
      refine ⟨?_, ?_⟩
      · rintro (heq | ⟨ha, hb, hidx⟩)
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
          have hba : b ≠ a := fun h ↦ hx_not (h ▸ List.mem_cons_self)
          refine ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba.symm, List.idxOf_cons_self]
        · refine ⟨List.mem_cons_of_mem _ ha, List.mem_cons_of_mem _ hb, ?_⟩
          have hxa : x ≠ a := fun h ↦ hx_not (h ▸ ha)
          have hxb : x ≠ b := fun h ↦ hx_not (h ▸ hb)
          rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb, hidx]
      · rintro ⟨ha, hb, hidx⟩
        rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
        · simp at hidx
        · have hab : a ≠ b := fun h ↦ hx_not (h ▸ hb')
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hab] at hidx
          rcases List.mem_cons.mp hb' with rfl | hb''
          · exact Or.inl rfl
          · have hyb : y ≠ b := fun h ↦ (List.nodup_cons.mp hnd').1 (h ▸ hb'')
            rw [List.idxOf_cons_ne _ hyb] at hidx; omega
        · have hba : b ≠ a := fun h ↦ hx_not (h ▸ ha')
          rw [List.idxOf_cons_self, List.idxOf_cons_ne _ hba] at hidx; omega
        · have hxa : x ≠ a := fun h ↦ hx_not (h ▸ ha')
          have hxb : x ≠ b := fun h ↦ hx_not (h ▸ hb')
          rw [List.idxOf_cons_ne _ hxa, List.idxOf_cons_ne _ hxb] at hidx
          exact Or.inr ⟨ha', hb', by omega⟩

private lemma idxOf_walk_lineEdges [DecidableEq Lab] {xs : List Lab} (hnd : xs.Nodup)
    {u v : Lab} {p : List Lab} (hp : IsRelWalk (lineEdges xs) u v p) :
    xs.idxOf v = xs.idxOf u + (p.length - 1) := by
  induction hp with
  | nil => simp
  | @cons a b _ _ hab hq ih =>
      have := ((mem_lineEdges_iff_idx hnd).mp hab).2.2; have := hq.length_pos
      simp only [List.length_cons]; omega

private lemma isRelWalk_lineEdges_append_dropLast :
    ∀ {xs : List Lab} (hne : xs ≠ []) (_hnd : xs.Nodup) (v : Lab),
      v ∈ xs → ∃ p : List Lab, IsRelWalk (lineEdges xs) (xs.head hne) v p
  | [], hne, _, _, _ => False.elim (hne rfl)
  | [x], _, _, v, hv => by rw [List.mem_singleton.mp hv]; exact ⟨[x], .nil x⟩
  | x :: y :: rest, _, hnd, v, hv => by
      rcases List.mem_cons.mp hv with rfl | htl
      · exact ⟨[v], .nil v⟩
      · obtain ⟨p, hp⟩ := isRelWalk_lineEdges_append_dropLast (xs := y :: rest)
          (List.cons_ne_nil _ _) (List.nodup_cons.mp hnd).2 v htl
        exact ⟨x :: p, .cons (mem_lineEdges_cons_cons.mpr (Or.inl rfl))
          (hp.mono fun _ h ↦ mem_lineEdges_cons_cons.mpr (Or.inr h))⟩

private lemma relLabels_lineEdges_of_two_le :
    ∀ {xs : List Lab}, 2 ≤ xs.length → ∀ z : Lab, z ∈ relLabels (lineEdges xs) ↔ z ∈ xs
  | [], hlen, _ | [_], hlen, _ => by simp at hlen
  | [x, y], _, z => by
      simp only [mem_relLabels_iff, mem_lineEdges_cons_cons, lineEdges_singleton,
        Finset.notMem_empty, or_false, Prod.mk.injEq, List.mem_cons, List.not_mem_nil]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact Or.inl rfl; exact Or.inr rfl]
      · rintro (rfl | rfl) <;> [exact ⟨y, Or.inl ⟨rfl, rfl⟩⟩; exact ⟨x, Or.inr ⟨rfl, rfl⟩⟩]
  | x :: y :: a :: rest, _, z => by
      have ih := relLabels_lineEdges_of_two_le (xs := y :: a :: rest) (by simp) z
      rw [mem_relLabels_iff] at ih ⊢
      refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hz ↦ ?_⟩
      · rcases hw with h | h <;> rcases mem_lineEdges_cons_cons.mp h with heq | htl
        · rw [(Prod.mk.inj heq).1]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih.mp ⟨w, Or.inl htl⟩)
        · rw [(Prod.mk.inj heq).2]; exact List.mem_cons_of_mem x List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih.mp ⟨w, Or.inr htl⟩)
      · rcases List.mem_cons.mp hz with rfl | htl
        · exact ⟨y, Or.inl (mem_lineEdges_cons_cons.mpr (Or.inl rfl))⟩
        · obtain ⟨w, hw | hw⟩ := ih.mpr htl <;>
            [exact ⟨w, Or.inl (mem_lineEdges_cons_cons.mpr (Or.inr hw))⟩;
             exact ⟨w, Or.inr (mem_lineEdges_cons_cons.mpr (Or.inr hw))⟩]

private lemma walk_inj_end_lineEdges {xs : List Lab} (hnd : xs.Nodup)
    {u v : Lab} {p₁ p₂ : List Lab} (h₁ : IsRelWalk (lineEdges xs) u v p₁)
    (h₂ : IsRelWalk (lineEdges xs) u v p₂) : p₁ = p₂ := by
  classical
  induction h₁ generalizing p₂ with
  | nil a =>
      cases h₂ with
      | nil => rfl
      | @cons _ b _ _ hab hq₂ =>
          have hidx := idxOf_walk_lineEdges hnd (.cons hab hq₂)
          have := hq₂.length_pos; simp only [List.length_cons] at hidx; omega
  | @cons a b₁ _ _ he₁ hr₁ ih₁ =>
      cases h₂ with
      | nil =>
          have hidx := idxOf_walk_lineEdges hnd (.cons he₁ hr₁)
          have := hr₁.length_pos; simp only [List.length_cons] at hidx; omega
      | @cons _ b₂ _ _ he₂ hr₂ =>
          have hb := lineEdges_out_unique hnd he₁ he₂; subst hb
          exact congrArg (a :: ·) (ih₁ hr₂)

private lemma isRelTree_lineEdges :
    ∀ {xs : List Lab} (_hnd : xs.Nodup), IsRelTree (lineEdges xs)
  | [], _ | [_], _ => by simp
  | x :: y :: rest, hnd => by
      classical
      intro _
      refine ⟨x, fst_mem_relLabels (mem_lineEdges_cons_cons.mpr (Or.inl rfl)), fun v hv ↦ ?_⟩
      obtain ⟨p, hp⟩ := isRelWalk_lineEdges_append_dropLast (List.cons_ne_nil _ _) hnd v
        ((relLabels_lineEdges_of_two_le (by simp) v).mp hv)
      exact ⟨p, hp, fun q hq ↦ walk_inj_end_lineEdges hnd hq hp⟩

private lemma lineEdges_nonempty_of_two_le :
    ∀ {xs : List Lab}, 2 ≤ xs.length → (lineEdges xs).Nonempty
  | [], h | [_], h => by simp at h
  | x :: y :: _, _ => ⟨(x, y), mem_lineEdges_cons_cons.mpr (Or.inl rfl)⟩

/-- Translates a linear nested sequent $\mathcal{G}$ of length $n$ into a line-shaped tree
sequent along a duplicate-free list of $n$ labels (requiring the sole component to be non-empty
when $n = 1$). -/
noncomputable def LinearNestedSequent.toTreeSequent (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) : TreeSequent Atm Lab where
  rel := lineEdges xs
  ant := collectSide Prod.fst xs G.toList
  con := collectSide Prod.snd xs G.toList
  isRelTree_rel := isRelTree_lineEdges hnd
  formLabels_subset hne z hz := by
    have htwo : 2 ≤ xs.length := by
      rcases xs with _ | ⟨x, _ | ⟨y, tl⟩⟩ <;>
        [exact False.elim (Finset.not_nonempty_empty hne);
         exact False.elim (Finset.not_nonempty_empty hne); simp]
    have hlen_list : xs.length = G.toList.length := by simpa using hlen
    refine (relLabels_lineEdges_of_two_le htwo z).mpr ?_
    rcases mem_seqFormLabels_iff.mp hz with ha | hc <;>
      [obtain ⟨φ, hφ⟩ := mem_formLabels_iff.mp ha; obtain ⟨φ, hφ⟩ := mem_formLabels_iff.mp hc] <;>
      exact mem_of_mem_collectSide hlen_list hφ
  card_formLabels_eq_one hemp := by
    have hle : xs.length ≤ 1 := by
      by_contra hgt
      exact Finset.not_nonempty_empty (hemp ▸ lineEdges_nonempty_of_two_le (by omega))
    have hlen1 : G.length = 1 := by have := G.length_pos; omega
    have hpre : G.prefixComps = [] := List.length_eq_zero_iff.mp (by
      rw [LinearNestedSequent.length_def] at hlen1; omega)
    rcases xs with _ | ⟨x, _ | _⟩
    · simp [hlen1] at hlen
    · have hne := hneSingle hlen1
      have heq : seqFormLabels (collectSide Prod.fst [x] G.toList)
          (collectSide Prod.snd [x] G.toList) = {x} := by
        ext z
        simp only [LinearNestedSequent.toList_def, hpre, List.nil_append, mem_seqFormLabels_iff,
          mem_formLabels_iff,
          mem_collectSide_iff Prod.fst (show [x].length = [(G.lastAnt, G.lastCon)].length from rfl),
          mem_collectSide_iff Prod.snd (show [x].length = [(G.lastAnt, G.lastCon)].length from rfl),
          Finset.mem_singleton]
        refine ⟨?_, ?_⟩
        · rintro (⟨ψ, i, hi, hxi, _⟩ | ⟨ψ, i, hi, hxi, _⟩) <;>
            · have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
              subst hi0; simpa using hxi.symm
        · rintro rfl
          rcases hne with ⟨φ, hA⟩ | ⟨φ, hC⟩
          · exact Or.inl ⟨φ, 0, by simp, rfl, hA⟩
          · exact Or.inr ⟨φ, 0, by simp, rfl, hC⟩
      rw [heq, Finset.card_singleton]
    · simp at hle

@[simp] theorem LinearNestedSequent.rel_toTreeSequent (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) :
    (G.toTreeSequent xs hlen hnd hneSingle).rel = lineEdges xs := by rfl

theorem LinearNestedSequent.mem_ant_toTreeSequent_iff (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) {z : Lab} {φ : Formula Atm} :
    (z, φ) ∈ (G.toTreeSequent xs hlen hnd hneSingle).ant ↔
      ∃ (i : ℕ) (hi : i < xs.length),
        xs[i] = z ∧ φ ∈ (G.toList[i]'(by simpa [hlen] using hi)).1 :=
  mem_collectSide_iff Prod.fst (by simpa using hlen)

theorem LinearNestedSequent.mem_con_toTreeSequent_iff (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) {z : Lab} {φ : Formula Atm} :
    (z, φ) ∈ (G.toTreeSequent xs hlen hnd hneSingle).con ↔
      ∃ (i : ℕ) (hi : i < xs.length),
        xs[i] = z ∧ φ ∈ (G.toList[i]'(by simpa [hlen] using hi)).2 :=
  mem_collectSide_iff Prod.snd (by simpa using hlen)

theorem LinearNestedSequent.labels_toTreeSequent (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) {z : Lab} :
    z ∈ (G.toTreeSequent xs hlen hnd hneSingle).labels ↔ z ∈ xs := by
  by_cases hlen1 : G.length = 1
  · obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp (hlen.trans hlen1)
    have hpre : G.prefixComps = [] := List.length_eq_zero_iff.mp (by
      rw [LinearNestedSequent.length_def] at hlen1; omega)
    have hx_mem : x ∈ (G.toTreeSequent [x] hlen hnd hneSingle).labels := by
      rcases hneSingle hlen1 with ⟨φ, hA⟩ | ⟨φ, hC⟩
      · exact TreeSequent.mem_labels_of_mem_ant (φ := φ)
          ((G.mem_ant_toTreeSequent_iff _ _ _ _).mpr
            ⟨0, by simp, rfl, by simpa [LinearNestedSequent.toList_def, hpre] using hA⟩)
      · exact TreeSequent.mem_labels_of_mem_con (φ := φ)
          ((G.mem_con_toTreeSequent_iff _ _ _ _).mpr
            ⟨0, by simp, rfl, by simpa [LinearNestedSequent.toList_def, hpre] using hC⟩)
    have hemp : (G.toTreeSequent [x] hlen hnd hneSingle).rel = ∅ := rfl
    rw [TreeSequent.labels_eq_singleton_root_of_empty hemp, Finset.mem_singleton] at hx_mem ⊢
    rw [List.mem_singleton, ← hx_mem]
  · have htwo : 2 ≤ xs.length := by have := G.length_pos; omega
    rw [TreeSequent.labels_eq_relLabels_of_nonempty (lineEdges_nonempty_of_two_le htwo),
      rel_toTreeSequent, relLabels_lineEdges_of_two_le htwo]

theorem LinearNestedSequent.isLine_toTreeSequent (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) :
    (G.toTreeSequent xs hlen hnd hneSingle).IsLine :=
  ⟨xs, List.ne_nil_of_length_pos (by have := G.length_pos; omega), hnd, rfl⟩

theorem LinearNestedSequent.isLeaf_toTreeSequent_iff (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) {z : Lab} :
    (G.toTreeSequent xs hlen hnd hneSingle).IsLeaf z ↔
      z = xs.getLast (List.ne_nil_of_length_pos (by have := G.length_pos; omega)) := by
  classical
  set hne_xs : xs ≠ [] := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
  set l := xs.getLast hne_xs
  have hl_leaf : (G.toTreeSequent xs hlen hnd hneSingle).IsLeaf l := by
    refine ⟨(G.labels_toTreeSequent xs hlen hnd hneSingle).mpr (List.getLast_mem hne_xs),
      fun w hw ↦ ?_⟩
    obtain ⟨_, hw_mem, hidx_w⟩ := (mem_lineEdges_iff_idx hnd).mp hw
    have hidx_l : xs.idxOf l = xs.length - 1 := by
      rw [show l = xs[xs.length - 1]'(by have := G.length_pos; omega) from
        List.getLast_eq_getElem hne_xs]
      exact idxOf_getElem_of_nodup hnd (xs.length - 1) (by have := G.length_pos; omega)
    have := List.idxOf_lt_length_of_mem hw_mem; have := G.length_pos; omega
  set S := G.toTreeSequent xs hlen hnd hneSingle
  have hL : S.IsLine := G.isLine_toTreeSequent xs hlen hnd hneSingle
  rw [S.isLeaf_iff_eq_uniqueLeaf hL, ← (S.isLeaf_iff_eq_uniqueLeaf hL).mp hl_leaf]

/-- Extracts the unique root-to-leaf walk of a line tree sequent `S` as a duplicate-free non-empty
list of labels `[x₁, ..., xₙ]`. -/
noncomputable def TreeSequent.lineWalk (S : TreeSequent Atm Lab) (hL : S.IsLine) : List Lab :=
  (S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose

theorem TreeSequent.lineWalk_spec (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    IsRelWalk S.rel S.root (S.uniqueLeaf hL) (S.lineWalk hL) :=
  (S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose_spec.1
theorem TreeSequent.lineWalk_ne_nil (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    S.lineWalk hL ≠ [] := (S.lineWalk_spec hL).ne_nil
theorem TreeSequent.lineWalk_nodup (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.lineWalk hL).Nodup := S.isRelTree_rel.nodup_of_walk (S.lineWalk_spec hL)

theorem TreeSequent.lineEdges_lineWalk (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    lineEdges (S.lineWalk hL) = S.rel := by
  refine Finset.Subset.antisymm (S.lineWalk_spec hL).lineEdges_subset fun ⟨a, b⟩ hab ↦ ?_
  classical
  let Rb : Finset Lab := S.labels.filter fun z ↦ ∃ q, IsRelWalk S.rel b z q
  obtain ⟨z, hz_Rb, hz_max⟩ := Finset.exists_max_image Rb S.depth
    ⟨b, Finset.mem_filter.mpr ⟨S.snd_mem_labels_of_mem_rel hab, ⟨[b], .nil b⟩⟩⟩
  obtain ⟨hz_mem, q, hq⟩ := Finset.mem_filter.mp hz_Rb
  have hz_out : ∀ w, (z, w) ∉ S.rel := fun w hzw ↦ by
    have := hz_max w (Finset.mem_filter.mpr
      ⟨S.snd_mem_labels_of_mem_rel hzw, ⟨q ++ [w], hq.snoc hzw⟩⟩)
    have := S.depth_eq_add_one_of_mem_rel hzw; omega
  have hz_eq : z = S.uniqueLeaf hL := (S.isLeaf_iff_eq_uniqueLeaf hL).mp ⟨hz_mem, hz_out⟩
  subst hz_eq
  obtain ⟨pa, hpa, _⟩ := S.existsUnique_walk_from_root (S.fst_mem_labels_of_mem_rel hab)
  have huniq := (S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose_spec.2 _
    ((hpa.snoc hab).append hq)
  obtain ⟨pre, hpre⟩ := hpa.exists_eq_append_singleton
  have hwalk_eq : S.lineWalk hL = pre ++ a :: b :: q.tail := by
    change (S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose = _
    rw [← huniq, hpre]; simp
  rw [hwalk_eq]; clear * -
  induction pre with
  | nil => exact mem_lineEdges_cons_cons.mpr (Or.inl rfl)
  | cons _ rest ih => cases rest with
    | nil => exact mem_lineEdges_cons_cons.mpr (Or.inr (mem_lineEdges_cons_cons.mpr (Or.inl rfl)))
    | cons _ _ => exact mem_lineEdges_cons_cons.mpr (Or.inr ih)

theorem TreeSequent.mem_lineWalk_iff (S : TreeSequent Atm Lab) (hL : S.IsLine) {z : Lab} :
    z ∈ S.lineWalk hL ↔ z ∈ S.labels := by
  by_cases hne : S.rel.Nonempty
  · have htwo : 2 ≤ (S.lineWalk hL).length := by
      by_contra hlt
      have hemp : lineEdges (S.lineWalk hL) = ∅ := by
        rcases h : S.lineWalk hL with _ | ⟨x, _ | _⟩ <;> simp_all
      exact hne.ne_empty (S.lineEdges_lineWalk hL ▸ hemp)
    rw [S.labels_eq_relLabels_of_nonempty hne, ← S.lineEdges_lineWalk hL]
    exact (relLabels_lineEdges_of_two_le htwo z).symm
  · have hemp : S.rel = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hleaf_eq : S.uniqueLeaf hL = S.root :=
      (S.isLeaf_iff_eq_root_of_empty hemp).mp (S.uniqueLeaf_isLeaf hL)
    have hwalk_eq : S.lineWalk hL = [S.root] :=
      ((S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose_spec.2
        [S.root] (hleaf_eq.symm ▸ .nil S.root)).symm
    rw [hwalk_eq, S.labels_eq_singleton_root_of_empty hemp, List.mem_singleton,
      Finset.mem_singleton]

theorem TreeSequent.getLast_lineWalk (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.lineWalk hL).getLast (S.lineWalk_ne_nil hL) = S.uniqueLeaf hL :=
  (S.lineWalk_spec hL).getLast_eq

/-- Translates any non-empty label chain `xs` into a linear nested sequent over `S` whose
components are `(slice S.ant x, slice S.con x)` for `x ∈ xs`. -/
noncomputable def TreeSequent.toLNSOfList (S : TreeSequent Atm Lab) (xs : List Lab)
    (hne : xs ≠ []) : LinearNestedSequent Atm :=
  ⟨xs.dropLast.map fun x ↦ (slice S.ant x, slice S.con x),
    slice S.ant (xs.getLast hne), slice S.con (xs.getLast hne)⟩

@[simp] theorem TreeSequent.prefixComps_toLNSOfList (S : TreeSequent Atm Lab) (xs : List Lab)
    (hne : xs ≠ []) :
    (S.toLNSOfList xs hne).prefixComps =
      xs.dropLast.map fun x ↦ (slice S.ant x, slice S.con x) := by
  rfl

@[simp] theorem TreeSequent.lastAnt_toLNSOfList (S : TreeSequent Atm Lab) (xs : List Lab)
    (hne : xs ≠ []) :
    (S.toLNSOfList xs hne).lastAnt = slice S.ant (xs.getLast hne) := by
  rfl

@[simp] theorem TreeSequent.lastCon_toLNSOfList (S : TreeSequent Atm Lab) (xs : List Lab)
    (hne : xs ≠ []) :
    (S.toLNSOfList xs hne).lastCon = slice S.con (xs.getLast hne) := by
  rfl

theorem TreeSequent.toLNSOfList_toList (S : TreeSequent Atm Lab) (xs : List Lab) (hne : xs ≠ []) :
    (S.toLNSOfList xs hne).toList = xs.map fun x ↦ (slice S.ant x, slice S.con x) := by
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  simp [toLNSOfList, LinearNestedSequent.toList]

@[simp] theorem TreeSequent.length_toLNSOfList (S : TreeSequent Atm Lab) (xs : List Lab)
    (hne : xs ≠ []) : (S.toLNSOfList xs hne).length = xs.length := by
  simpa using congrArg List.length (S.toLNSOfList_toList xs hne)

/-- Canonical linear nested sequent $\mathsf{LNS}(S)$ associated to a line tree sequent `S` along
its root-to-leaf walk. -/
noncomputable def TreeSequent.toLNS (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    LinearNestedSequent Atm :=
  S.toLNSOfList (S.lineWalk hL) (S.lineWalk_ne_nil hL)

lemma TreeSequent.toLNS_def (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    S.toLNS hL = S.toLNSOfList (S.lineWalk hL) (S.lineWalk_ne_nil hL) := by rfl
@[simp] theorem TreeSequent.length_toLNS (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.toLNS hL).length = (S.lineWalk hL).length :=
  S.length_toLNSOfList (S.lineWalk hL) (S.lineWalk_ne_nil hL)
theorem TreeSequent.toLNS_toList (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.toLNS hL).toList = (S.lineWalk hL).map fun x ↦ (slice S.ant x, slice S.con x) :=
  S.toLNSOfList_toList (S.lineWalk hL) (S.lineWalk_ne_nil hL)
@[simp] theorem TreeSequent.lastAnt_toLNS (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.toLNS hL).lastAnt = slice S.ant (S.uniqueLeaf hL) := by
  simp [TreeSequent.toLNS, TreeSequent.toLNSOfList, S.getLast_lineWalk hL]
@[simp] theorem TreeSequent.lastCon_toLNS (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.toLNS hL).lastCon = slice S.con (S.uniqueLeaf hL) := by
  simp [TreeSequent.toLNS, TreeSequent.toLNSOfList, S.getLast_lineWalk hL]

theorem TreeSequent.toLNSOfList_append_singleton (S : TreeSequent Atm Lab) (xs : List Lab)
    (hne : xs ≠ []) (y : Lab) :
    S.toLNSOfList (xs ++ [y]) (List.append_ne_nil_of_right_ne_nil xs (List.cons_ne_nil y [])) =
      (S.toLNSOfList xs hne).snoc (slice S.ant y) (slice S.con y) := by
  ext1 <;> [rw [LinearNestedSequent.prefixComps_snoc, S.toLNSOfList_toList]; skip; skip] <;>
    simp [toLNSOfList]

theorem TreeSequent.toLNS_initSequent (x : Lab) (φ : Formula Atm) :
    (initSequent x φ).toLNS (isLine_initSequent x φ) = LinearNestedSequent.init φ := by
  set S := initSequent x φ; set hL := isLine_initSequent x φ
  have hleaf : S.uniqueLeaf hL = x := by
    symm; rw [← S.isLeaf_iff_eq_uniqueLeaf hL, isLeaf_initSequent_iff]
  have hwalk : S.lineWalk hL = [x] :=
    ((S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose_spec.2 [x]
      (by rw [root_initSequent, hleaf]; exact .nil x)).symm
  ext1
  · change (S.lineWalk hL).dropLast.map _ = []; rw [hwalk]; rfl
  · rw [lastAnt_toLNS, hleaf]; ext ψ; simp
  · rw [lastCon_toLNS, hleaf]; ext ψ; simp

theorem TreeSequent.hasNonemptyLast_toLNS_of_len_one (S : TreeSequent Atm Lab) (hL : S.IsLine)
    (hlen1 : (S.toLNS hL).length = 1) : (S.toLNS hL).HasNonemptyLast := by
  obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp (S.length_toLNS hL ▸ hlen1)
  have hemp : S.rel = ∅ := by rw [← S.lineEdges_lineWalk hL, hx]; simp
  have hx_mem : x ∈ S.labels := (S.mem_lineWalk_iff hL).mp (hx ▸ List.mem_cons_self)
  have hx_leaf : S.uniqueLeaf hL = x := by rw [← S.getLast_lineWalk hL]; simp [hx]
  rw [S.labels_eq_seqFormLabels_of_empty hemp, mem_seqFormLabels_iff,
    mem_formLabels_iff, mem_formLabels_iff] at hx_mem
  rcases hx_mem with ⟨φ, hφ⟩ | ⟨φ, hφ⟩ <;>
    [exact Or.inl ⟨φ, by rw [lastAnt_toLNS, hx_leaf, mem_slice_iff]; exact hφ⟩;
     exact Or.inr ⟨φ, by rw [lastCon_toLNS, hx_leaf, mem_slice_iff]; exact hφ⟩]

/-- Round-trip identity from line tree sequents to linear nested sequents and back. -/
theorem TreeSequent.toTreeSequent_toLNS (S : TreeSequent Atm Lab) (hL : S.IsLine) :
    (S.toLNS hL).toTreeSequent (S.lineWalk hL) (S.length_toLNS hL).symm (S.lineWalk_nodup hL)
      (S.hasNonemptyLast_toLNS_of_len_one hL) = S := by
  ext ⟨a, b⟩
  · rw [LinearNestedSequent.rel_toTreeSequent, S.lineEdges_lineWalk hL]
  · rw [LinearNestedSequent.mem_ant_toTreeSequent_iff]
    refine ⟨fun ⟨i, hi, hxa, hφ⟩ ↦ ?_, fun ha ↦ ?_⟩
    · simp only [S.toLNS_toList, List.getElem_map, mem_slice_iff, hxa] at hφ; exact hφ
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
        ((S.mem_lineWalk_iff hL).mpr (S.mem_labels_of_mem_ant ha))
      exact ⟨i, hi, rfl, by simp [S.toLNS_toList, ha]⟩
  · rw [LinearNestedSequent.mem_con_toTreeSequent_iff]
    refine ⟨fun ⟨i, hi, hxa, hφ⟩ ↦ ?_, fun hc ↦ ?_⟩
    · simp only [S.toLNS_toList, List.getElem_map, mem_slice_iff, hxa] at hφ; exact hφ
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp
        ((S.mem_lineWalk_iff hL).mpr (S.mem_labels_of_mem_con hc))
      exact ⟨i, hi, rfl, by simp [S.toLNS_toList, hc]⟩

private lemma isRelWalk_lineEdges_self :
    ∀ {xs : List Lab} (hne : xs ≠ []),
      IsRelWalk (lineEdges xs) (xs.head hne) (xs.getLast hne) xs
  | [], hne => False.elim (hne rfl)
  | [x], _ => .nil x
  | _ :: y :: rest, _ =>
      .cons (mem_lineEdges_cons_cons.mpr (Or.inl rfl))
        ((isRelWalk_lineEdges_self (xs := y :: rest) (List.cons_ne_nil y rest)).mono
          fun _ h ↦ mem_lineEdges_cons_cons.mpr (Or.inr h))

/-- Round-trip identity from linear nested sequents to line tree sequents and back. -/
theorem LinearNestedSequent.toLNS_toTreeSequent (G : LinearNestedSequent Atm) (xs : List Lab)
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) :
    (G.toTreeSequent xs hlen hnd hneSingle).toLNS
      (G.isLine_toTreeSequent xs hlen hnd hneSingle) = G := by
  set S := G.toTreeSequent xs hlen hnd hneSingle
  set hL : S.IsLine := G.isLine_toTreeSequent xs hlen hnd hneSingle
  have hne : xs ≠ [] := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
  have hwalk_xs : S.lineWalk hL = xs := by
    have hleaf_eq : S.uniqueLeaf hL = xs.getLast hne :=
      (G.isLeaf_toTreeSequent_iff xs hlen hnd hneSingle).mp (S.uniqueLeaf_isLeaf hL)
    have hroot_eq : S.root = xs.head hne := by
      by_cases hrel_ne : S.rel.Nonempty
      · rcases xs with _ | ⟨x, rest⟩
        · exact False.elim (hne rfl)
        · by_contra hne_r
          obtain ⟨p_rx, hprx, _⟩ := S.existsUnique_walk_from_root
            ((G.labels_toTreeSequent _ hlen hnd hneSingle).mpr List.mem_cons_self)
          obtain ⟨u, _, _, hux, _⟩ := hprx.unsnoc_of_ne (Ne.symm hne_r)
          classical obtain ⟨_, _, hidx⟩ := (mem_lineEdges_iff_idx hnd).mp hux; simp at hidx
      · have hemp : S.rel = ∅ := Finset.not_nonempty_iff_eq_empty.mp hrel_ne
        have hxs1 : xs.length ≤ 1 := by
          by_contra hgt; exact hrel_ne (lineEdges_nonempty_of_two_le (by omega))
        rcases xs with _ | ⟨x, _ | _⟩
        · exact False.elim (hne rfl)
        · have hx_mem := (G.labels_toTreeSequent [x] hlen hnd hneSingle).mpr List.mem_cons_self
          rw [S.labels_eq_singleton_root_of_empty hemp, Finset.mem_singleton] at hx_mem
          exact hx_mem.symm
        · simp at hxs1
    exact ((S.existsUnique_walk_from_root (S.uniqueLeaf_isLeaf hL).1).choose_spec.2 xs
      (by rw [hroot_eq, hleaf_eq]; exact isRelWalk_lineEdges_self hne)).symm
  have hlen_list : xs.length = G.toList.length := by simpa using hlen
  have hlist_eq : (S.toLNS hL).toList = G.toList := by
    rw [S.toLNS_toList, hwalk_xs]
    refine List.ext_getElem (by simp [hlen_list]) fun i hi₁ _ ↦ ?_
    have hi_xs : i < xs.length := by simpa using hi₁
    simp only [List.getElem_map]; ext1 <;> ext φ
    · rw [mem_slice_iff, G.mem_ant_toTreeSequent_iff]
      refine ⟨fun ⟨j, hj, hxj, hφ⟩ ↦ ?_, fun hφ ↦ ⟨i, hi_xs, rfl, hφ⟩⟩
      have hij : j = i := congrArg Fin.val (hnd.get_inj_iff.mp hxj); subst hij; exact hφ
    · rw [mem_slice_iff, G.mem_con_toTreeSequent_iff]
      refine ⟨fun ⟨j, hj, hxj, hφ⟩ ↦ ?_, fun hφ ↦ ⟨i, hi_xs, rfl, hφ⟩⟩
      have hij : j = i := congrArg Fin.val (hnd.get_inj_iff.mp hxj); subst hij; exact hφ
  have hlen_pre : (S.toLNS hL).prefixComps.length = G.prefixComps.length := by
    have := congrArg List.length hlist_eq
    simp only [LinearNestedSequent.toList_def, List.length_append, List.length_singleton] at this
    omega
  ext1
  · exact List.append_inj_left hlist_eq hlen_pre
  · exact (Prod.mk.inj (by simpa using List.append_inj_right hlist_eq hlen_pre)).1
  · exact (Prod.mk.inj (by simpa using List.append_inj_right hlist_eq hlen_pre)).2

theorem LinearNestedSequent.isValid_toTreeSequent_iff (G : LinearNestedSequent Atm)
    (xs : List Lab) (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hneSingle : G.length = 1 → G.HasNonemptyLast) :
    (G.toTreeSequent xs hlen hnd hneSingle).IsValid ↔ G.IsValid := by
  classical
  let S := G.toTreeSequent xs hlen hnd hneSingle
  have hlen_list : xs.length = G.toList.length := by simpa using hlen
  refine ⟨fun hS M ws hws hchain hAnt ↦ ?_, fun hG M μ ⟨hRel, hAnt⟩ ↦ ?_⟩
  · have hws_eq : ws.length = xs.length := hws.trans hlen.symm
    let μ : Assignment Lab M := fun z ↦
      if hz : z ∈ xs then ws[xs.idxOf z]'(hws_eq ▸ List.idxOf_lt_length_of_mem hz)
      else ws[0]'(by rw [hws]; exact G.length_pos)
    have hμ_get : ∀ (i : ℕ) (hi : i < xs.length),
        μ (xs[i]'hi) = ws[i]'(hws_eq ▸ hi) := fun i hi ↦ by
      simp only [μ, List.getElem_mem hi, ↓reduceDIte]
      congr 1; exact idxOf_getElem_of_nodup hnd i hi
    have hrel_μ : ∀ a b : Lab, (a, b) ∈ S.rel → (μ a, μ b) ∈ M.rel := fun a b hab ↦ by
      obtain ⟨ha, hb, hidx⟩ := (mem_lineEdges_iff_idx hnd).mp hab
      simpa [μ, ha, hb, hidx] using (List.isChain_iff_getElem.mp hchain) (xs.idxOf a)
        (by rw [hws_eq, ← hidx]; exact List.idxOf_lt_length_of_mem hb)
    have hant_μ : ∀ (a : Lab) (φ : Formula Atm), (a, φ) ∈ S.ant → M.Satisfies (μ a) φ := by
      intro a φ ha
      obtain ⟨i, hi, rfl, hφ⟩ := (G.mem_ant_toTreeSequent_iff xs hlen hnd hneSingle).mp ha
      rw [hμ_get i hi]; exact (List.forall₂_iff_get.mp hAnt).2 i (hws_eq ▸ hi) (hlen_list ▸ hi) φ hφ
    obtain ⟨y, ψ, hy_con, hsat⟩ := hS M μ ⟨hrel_μ, hant_μ⟩
    obtain ⟨i, hi, rfl, hψ⟩ := (G.mem_con_toTreeSequent_iff xs hlen hnd hneSingle).mp hy_con
    rw [hμ_get i hi] at hsat
    exact ⟨(ws[i]'(hws_eq ▸ hi), G.toList[i]'(hlen_list ▸ hi)), List.mem_iff_getElem.mpr
      ⟨i, by rw [List.length_zip, hws_eq, ← hlen_list, min_self]; exact hi, List.getElem_zip⟩,
      ψ, hψ, hsat⟩
  · let ws : List M.World := xs.map μ
    have hchain : List.IsChain (fun a b ↦ (a, b) ∈ M.rel) ws :=
      List.isChain_iff_getElem.mpr fun i hi ↦ by
        simp only [ws, List.length_map] at hi ⊢; simp only [List.getElem_map]
        exact hRel (xs[i]'_) (xs[i + 1]'hi) ((mem_lineEdges_iff_idx hnd).mpr
          ⟨List.getElem_mem _, List.getElem_mem hi, by
            rw [idxOf_getElem_of_nodup hnd i _, idxOf_getElem_of_nodup hnd (i + 1) hi]⟩)
    have hAnt_ws : List.Forall₂ (fun w c ↦ ∀ φ ∈ c.1, M.Satisfies w φ) ws G.toList := by
      refine List.forall₂_iff_get.mpr ⟨by simp [ws, hlen], fun i hi₁ _ φ hφ ↦ ?_⟩
      have hi_xs : i < xs.length := by simpa [ws] using hi₁
      rw [show ws.get ⟨i, hi₁⟩ = μ (xs[i]'hi_xs) by simp [ws]]
      exact hAnt _ φ ((G.mem_ant_toTreeSequent_iff _ _ _ _).mpr ⟨i, hi_xs, rfl, hφ⟩)
    obtain ⟨p, hp, ψ, hψ, hsat⟩ := hG M ws (by simp [ws, hlen]) hchain hAnt_ws
    obtain ⟨i, hi, hpeq⟩ := List.mem_iff_getElem.mp hp
    simp only [List.length_zip, ws, List.length_map, hlen_list, min_self] at hi
    have hi_xs : i < xs.length := hlen_list ▸ hi
    rw [show p = (μ (xs[i]'hi_xs), G.toList[i]'hi) by simpa [ws] using hpeq.symm] at hψ hsat
    exact ⟨xs[i]'hi_xs, ψ, (G.mem_con_toTreeSequent_iff _ _ _ _).mpr ⟨i, hi_xs, rfl, hψ⟩, hsat⟩

/-! ### Structural Translation Helpers -/

private lemma toTreeSequent_eq_of_snoc_mod {G G' : LinearNestedSequent Atm}
    {xs : List Lab} (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hne : G.length = 1 → G.HasNonemptyLast) (hpre : G'.prefixComps = G.prefixComps)
    (hlen' : xs.length = G'.length) (hne' : G'.length = 1 → G'.HasNonemptyLast) :
    let hne_xs := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
    let l := xs.getLast hne_xs
    (∀ z φ, (z, φ) ∈ (G'.toTreeSequent xs hlen' hnd hne').ant ↔
      (z ≠ l ∧ (z, φ) ∈ (G.toTreeSequent xs hlen hnd hne).ant) ∨ (z = l ∧ φ ∈ G'.lastAnt)) ∧
    (∀ z φ, (z, φ) ∈ (G'.toTreeSequent xs hlen' hnd hne').con ↔
      (z ≠ l ∧ (z, φ) ∈ (G.toTreeSequent xs hlen hnd hne).con) ∨ (z = l ∧ φ ∈ G'.lastCon)) := by
  intro hne_xs l
  have hpre_eq : G.prefixComps.length = xs.length - 1 := by
    rw [hlen, LinearNestedSequent.length_def]; omega
  have hsplit : xs = xs.dropLast ++ [l] := (List.dropLast_append_getLast hne_xs).symm
  have hlen_drop : xs.dropLast.length = G.prefixComps.length := by
    rw [List.length_dropLast, hpre_eq]
  have hlen_drop' : xs.dropLast.length = G'.prefixComps.length := hpre.symm ▸ hlen_drop
  have hl_not_drop : l ∉ xs.dropLast := by
    have hnd' := hnd; rw [hsplit, List.nodup_append] at hnd'
    exact fun h ↦ hnd'.2.2 l h l (List.mem_singleton_self l) rfl
  have hside : ∀ (side : Finset (Formula Atm) × Finset (Formula Atm) → Finset (Formula Atm))
      (z : Lab) (φ : Formula Atm),
      (z, φ) ∈ collectSide side xs G'.toList ↔
        (z ≠ l ∧ (z, φ) ∈ collectSide side xs G.toList) ∨
          (z = l ∧ φ ∈ side (G'.lastAnt, G'.lastCon)) := fun side z φ ↦ by
    conv_lhs => rw [hsplit, LinearNestedSequent.toList_def]
    rw [collectSide_snoc side hlen_drop' l (G'.lastAnt, G'.lastCon), hpre]
    conv_rhs => rw [hsplit, LinearNestedSequent.toList_def,
      collectSide_snoc side hlen_drop l (G.lastAnt, G.lastCon)]
    refine ⟨?_, ?_⟩
    · rintro (hdrop | ⟨rfl, hφ⟩)
      · exact Or.inl ⟨fun hzl ↦ hl_not_drop (hzl ▸ mem_of_mem_collectSide hlen_drop hdrop),
          Or.inl hdrop⟩
      · exact Or.inr ⟨rfl, hφ⟩
    · rintro (⟨hzl, hdrop | ⟨rfl, _⟩⟩ | ⟨rfl, hφ⟩)
      · exact Or.inl hdrop
      · exact False.elim (hzl rfl)
      · exact Or.inr ⟨rfl, hφ⟩
  exact ⟨hside Prod.fst, hside Prod.snd⟩

/-- Rewrites `toTreeSequent` after inserting a formula into the rightmost antecedent. -/
theorem toTreeSequent_eq_insertAnt_last {G G' : LinearNestedSequent Atm}
    {xs : List Lab} (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hne : G.length = 1 → G.HasNonemptyLast) (hpre : G'.prefixComps = G.prefixComps)
    (ψ : Formula Atm) (hant : G'.lastAnt = insertFormula ψ G.lastAnt)
    (hcon : G'.lastCon = G.lastCon) (hlen' : xs.length = G'.length)
    (hne' : G'.length = 1 → G'.HasNonemptyLast) :
    let hne_xs := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
    let l := xs.getLast hne_xs
    have hl : l ∈ (G.toTreeSequent xs hlen hnd hne).labels :=
      (G.labels_toTreeSequent xs hlen hnd hne).mpr (List.getLast_mem hne_xs)
    G'.toTreeSequent xs hlen' hnd hne' =
      (G.toTreeSequent xs hlen hnd hne).insertAnt l hl ψ := by
  intro hne_xs l hl
  obtain ⟨hA', hC'⟩ := toTreeSequent_eq_of_snoc_mod hlen hnd hne hpre hlen' hne'
  obtain ⟨hA, hC⟩ := toTreeSequent_eq_of_snoc_mod hlen hnd hne (G' := G) rfl hlen hne
  ext ⟨z, φ⟩
  · rfl
  · rw [hA' z φ, TreeSequent.ant_insertAnt, mem_insertForm_iff, hant, mem_insertFormula_iff]
    have hAz := hA z φ
    by_cases hzl : z = l
    · subst hzl; simp only [Prod.mk.injEq, true_and] at hAz ⊢; rw [hAz]; tauto
    · have hzl' : z ≠ xs.getLast hne_xs := hzl
      simp only [Prod.mk.injEq, hzl, hzl', false_and, false_or, ne_eq, not_false_eq_true, true_and,
        or_false]
  · rw [hC' z φ, TreeSequent.con_insertAnt, hcon]; exact (hC z φ).symm

/-- Rewrites `toTreeSequent` after inserting a formula into the rightmost consequent. -/
theorem toTreeSequent_eq_insertCon_last {G G' : LinearNestedSequent Atm}
    {xs : List Lab} (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hne : G.length = 1 → G.HasNonemptyLast) (hpre : G'.prefixComps = G.prefixComps)
    (ψ : Formula Atm) (hant : G'.lastAnt = G.lastAnt)
    (hcon : G'.lastCon = insertFormula ψ G.lastCon) (hlen' : xs.length = G'.length)
    (hne' : G'.length = 1 → G'.HasNonemptyLast) :
    let hne_xs := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
    let l := xs.getLast hne_xs
    have hl : l ∈ (G.toTreeSequent xs hlen hnd hne).labels :=
      (G.labels_toTreeSequent xs hlen hnd hne).mpr (List.getLast_mem hne_xs)
    G'.toTreeSequent xs hlen' hnd hne' =
      (G.toTreeSequent xs hlen hnd hne).insertCon l hl ψ := by
  intro hne_xs l hl
  obtain ⟨hA', hC'⟩ := toTreeSequent_eq_of_snoc_mod hlen hnd hne hpre hlen' hne'
  obtain ⟨hA, hC⟩ := toTreeSequent_eq_of_snoc_mod hlen hnd hne (G' := G) rfl hlen hne
  ext ⟨z, φ⟩
  · rfl
  · rw [hA' z φ, TreeSequent.ant_insertCon, hant]; exact (hA z φ).symm
  · rw [hC' z φ, TreeSequent.con_insertCon, mem_insertForm_iff, hcon, mem_insertFormula_iff]
    have hCz := hC z φ
    by_cases hzl : z = l
    · subst hzl; simp only [Prod.mk.injEq, true_and] at hCz ⊢; rw [hCz]; tauto
    · have hzl' : z ≠ xs.getLast hne_xs := hzl
      simp only [Prod.mk.injEq, hzl, hzl', false_and, false_or, ne_eq, not_false_eq_true, true_and,
        or_false]

/-- Any antecedent formula in the last component sits at the leaf label of `toTreeSequent`. -/
theorem mem_ant_last_toTreeSequent {G : LinearNestedSequent Atm} {xs : List Lab}
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hne : G.length = 1 → G.HasNonemptyLast) {φ : Formula Atm} (hφ : φ ∈ G.lastAnt) :
    (xs.getLast (List.ne_nil_of_length_pos (by have := G.length_pos; omega)), φ) ∈
      (G.toTreeSequent xs hlen hnd hne).ant :=
  ((toTreeSequent_eq_of_snoc_mod hlen hnd hne (G' := G) rfl hlen hne).1 _ φ).mpr (Or.inr ⟨rfl, hφ⟩)

/-- Any consequent formula in the last component sits at the leaf label of `toTreeSequent`. -/
theorem mem_con_last_toTreeSequent {G : LinearNestedSequent Atm} {xs : List Lab}
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hne : G.length = 1 → G.HasNonemptyLast) {φ : Formula Atm} (hφ : φ ∈ G.lastCon) :
    (xs.getLast (List.ne_nil_of_length_pos (by have := G.length_pos; omega)), φ) ∈
      (G.toTreeSequent xs hlen hnd hne).con :=
  ((toTreeSequent_eq_of_snoc_mod hlen hnd hne (G' := G) rfl hlen hne).2 _ φ).mpr (Or.inr ⟨rfl, hφ⟩)

/-- Exhibits the penultimate label edge and antecedent box formula under `snoc` translation. -/
theorem penultimate_edge_and_ant {G₀ : LinearNestedSequent Atm} {Z W : Finset (Formula Atm)}
    {xs : List Lab} (hlen : xs.length = (G₀.snoc Z W).length) (hnd : xs.Nodup)
    (hne : (G₀.snoc Z W).length = 1 → (G₀.snoc Z W).HasNonemptyLast)
    {φ : Formula Atm} (hbox : φ.box ∈ G₀.lastAnt) :
    let hne_xs := List.ne_nil_of_length_pos (by simp [hlen])
    let l := xs.getLast hne_xs
    let S := (G₀.snoc Z W).toTreeSequent xs hlen hnd hne
    ∃ x : Lab, (x, l) ∈ S.rel ∧ (x, φ.box) ∈ S.ant := by
  intro hne_xs l S
  classical
  have hlen_snoc : xs.length = G₀.length + 1 := by simpa using hlen
  have htwo_xs : 2 ≤ xs.length := by have := G₀.length_pos; omega
  have hl_idx : l = xs[xs.length - 1]'(by omega) := List.getLast_eq_getElem hne_xs
  refine ⟨xs[xs.length - 2]'(by omega), ?_, ?_⟩
  · rw [LinearNestedSequent.rel_toTreeSequent, mem_lineEdges_iff_idx hnd]
    refine ⟨List.getElem_mem _, List.getLast_mem hne_xs, ?_⟩
    rw [hl_idx, idxOf_getElem_of_nodup hnd (xs.length - 2) _,
      idxOf_getElem_of_nodup hnd (xs.length - 1) _]; omega
  · rw [(G₀.snoc Z W).mem_ant_toTreeSequent_iff]
    have hi_pen : xs.length - 2 = G₀.prefixComps.length := by
      rw [hlen_snoc, LinearNestedSequent.length_def]; omega
    have hlt_to : G₀.prefixComps.length < G₀.toList.length := by
      simp [LinearNestedSequent.length_def]
    exact ⟨xs.length - 2, by omega, rfl, by
      simpa [LinearNestedSequent.toList_def, hi_pen, List.getElem_append_left hlt_to] using hbox⟩

/-- Rewrites `toTreeSequent` of `(G.snoc {φ.box} {φ})` along `(xs ++ [y])` as `extendBoxDB`. -/
theorem toTreeSequent_snoc_extendBoxDB {G : LinearNestedSequent Atm} {xs : List Lab}
    (hlen : xs.length = G.length) (hnd : xs.Nodup)
    (hne : G.length = 1 → G.HasNonemptyLast) {y : Lab}
    (hy : y ∉ (G.toTreeSequent xs hlen hnd hne).labels) (φ : Formula Atm)
    {hx_mem : xs.getLast (List.ne_nil_of_length_pos (by have := G.length_pos; omega)) ∈
      (G.toTreeSequent xs hlen hnd hne).labels}
    (hnd' : (xs ++ [y]).Nodup) (hlen₁ : (xs ++ [y]).length = (G.snoc {φ.box} {φ}).length)
    (hne₁ : (G.snoc {φ.box} {φ}).length = 1 → (G.snoc {φ.box} {φ}).HasNonemptyLast) :
    (G.snoc {φ.box} {φ}).toTreeSequent (xs ++ [y]) hlen₁ hnd' hne₁ =
      (G.toTreeSequent xs hlen hnd hne).extendBoxDB
        (xs.getLast (List.ne_nil_of_length_pos (by have := G.length_pos; omega)))
        y hx_mem hy φ := by
  have hne_xs : xs ≠ [] := List.ne_nil_of_length_pos (by have := G.length_pos; omega)
  have hlen_list : xs.length = G.toList.length := by simpa using hlen
  ext ⟨a, b⟩
  · change (a, b) ∈ lineEdges (xs ++ [y]) ↔ _
    rw [lineEdges_append_singleton hne_xs y, TreeSequent.rel_extendBoxDB,
      LinearNestedSequent.rel_toTreeSequent]
  · change (a, b) ∈ collectSide Prod.fst (xs ++ [y]) (G.toList ++ [({φ.box}, {φ})]) ↔ _
    rw [collectSide_snoc Prod.fst hlen_list y ({φ.box}, {φ}), TreeSequent.ant_extendBoxDB,
      mem_insertForm_iff]
    simp [Prod.mk.injEq, or_comm]; rfl
  · change (a, b) ∈ collectSide Prod.snd (xs ++ [y]) (G.toList ++ [({φ.box}, {φ})]) ↔ _
    rw [collectSide_snoc Prod.snd hlen_list y ({φ.box}, {φ}), TreeSequent.con_extendBoxDB,
      mem_insertForm_iff]
    simp [Prod.mk.injEq, or_comm]; rfl

/-- Splits `S.toLNS` at the unique leaf into prefix `G₀.snoc` when `x` is the unique parent. -/
theorem mem_lineWalk_rel_unique_parent {S : TreeSequent Atm Lab} (hL : S.IsLine)
    {x : Lab} (hx : (x, S.uniqueLeaf hL) ∈ S.rel) :
    ∃ (G₀ : LinearNestedSequent Atm),
      S.toLNS hL = G₀.snoc (slice S.ant (S.uniqueLeaf hL)) (slice S.con (S.uniqueLeaf hL)) ∧
        (∀ φ : Formula Atm, (x, φ) ∈ S.ant → φ ∈ G₀.lastAnt) := by
  classical
  have hne := S.lineWalk_ne_nil hL; have hnd := S.lineWalk_nodup hL
  obtain ⟨hx_mem, hl_mem, hidx⟩ :=
    (mem_lineEdges_iff_idx hnd).mp ((S.lineEdges_lineWalk hL).symm ▸ hx)
  have hlen_two : 2 ≤ (S.lineWalk hL).length := by have := List.idxOf_lt_length_of_mem hl_mem; omega
  have hdrop_ne : (S.lineWalk hL).dropLast ≠ [] := fun hd ↦ by
    have := congrArg List.length hd; simp at this; omega
  have hx_idx : (S.lineWalk hL).idxOf x = (S.lineWalk hL).length - 2 := by
    have h1 := List.idxOf_lt_length_of_mem hl_mem
    have h2 := (List.getElem_idxOf h1).trans (S.getLast_lineWalk hL ▸ List.getLast_eq_getElem hne)
    have hidx_l : (S.lineWalk hL).idxOf (S.uniqueLeaf hL) = (S.lineWalk hL).length - 1 := by
      simpa using congrArg Fin.val (hnd.get_inj_iff.mp h2)
    omega
  let pre := (S.lineWalk hL).dropLast
  refine ⟨S.toLNSOfList pre hdrop_ne, ?_, fun φ hxφ ↦ ?_⟩
  · have heq : S.lineWalk hL = pre ++ [S.uniqueLeaf hL] := by
      rw [← S.getLast_lineWalk hL]; exact (List.dropLast_append_getLast hne).symm
    rw [← S.toLNSOfList_append_singleton pre hdrop_ne (S.uniqueLeaf hL)]
    refine LinearNestedSequent.ext ?_ (by simp) (by simp)
    change (S.lineWalk hL).dropLast.map _ = (pre ++ [S.uniqueLeaf hL]).dropLast.map _; rw [← heq]
  · have hx_last : pre.getLast hdrop_ne = x := by
      rw [List.getLast_eq_getElem hdrop_ne, List.getElem_dropLast]
      have hlen_pre : pre.length - 1 = (S.lineWalk hL).idxOf x := by
        simp only [pre, List.length_dropLast, hx_idx]; omega
      exact (show (S.lineWalk hL)[pre.length - 1]'(by omega) =
          (S.lineWalk hL)[(S.lineWalk hL).idxOf x]'(List.idxOf_lt_length_of_mem hx_mem) by
        congr 1).trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_mem))
    change φ ∈ slice S.ant (pre.getLast hdrop_ne); rwa [hx_last, mem_slice_iff]

private lemma lineWalk_eq_of_rel_eq_of_labels_eq {S₁ S₂ : TreeSequent Atm Lab}
    (hL₁ : S₁.IsLine) (hL₂ : S₂.IsLine) (hrel : S₁.rel = S₂.rel)
    (hlab : S₁.labels = S₂.labels) :
    S₁.uniqueLeaf hL₁ = S₂.uniqueLeaf hL₂ ∧ S₁.lineWalk hL₁ = S₂.lineWalk hL₂ := by
  have hleaf : S₁.uniqueLeaf hL₁ = S₂.uniqueLeaf hL₂ :=
    (S₂.isLeaf_iff_eq_uniqueLeaf hL₂).mp
      ⟨hlab ▸ (S₁.uniqueLeaf_isLeaf hL₁).1,
        fun w hw ↦ (S₁.uniqueLeaf_isLeaf hL₁).2 w (hrel.symm ▸ hw)⟩
  refine ⟨hleaf, ?_⟩
  have hsub₁₂ : S₁.rel ⊆ S₂.rel := by rw [hrel]
  have hsub₂₁ : S₂.rel ⊆ S₁.rel := by rw [hrel]
  have hw1 := (S₁.lineWalk_spec hL₁).mono hsub₁₂
  have hroot : S₁.root = S₂.root :=
    (S₂.eq_root_iff_forall_existsUnique_walk).mp ⟨hlab ▸ S₁.root_mem_labels, fun y hy ↦ by
      obtain ⟨p, hp, hp_uniq⟩ := S₁.existsUnique_walk_from_root (hlab.symm ▸ hy)
      exact ⟨p, hp.mono hsub₁₂, fun q hq ↦ hp_uniq q (hq.mono hsub₂₁)⟩⟩
  rw [hroot, hleaf] at hw1
  exact (S₂.existsUnique_walk_from_root (S₂.uniqueLeaf_isLeaf hL₂).1).choose_spec.2
    (S₁.lineWalk hL₁) hw1

private lemma mem_dropLast_lineWalk_ne_leaf {S : TreeSequent Atm Lab} (hL : S.IsLine) {x : Lab}
    (hxLeaf : S.IsLeaf x) {z : Lab} (hz : z ∈ (S.lineWalk hL).dropLast) : z ≠ x := by
  have hnd := S.lineWalk_nodup hL
  rw [(List.dropLast_append_getLast (S.lineWalk_ne_nil hL)).symm, S.getLast_lineWalk hL,
    ← (S.isLeaf_iff_eq_uniqueLeaf hL).mp hxLeaf] at hnd
  exact (List.nodup_append.mp hnd).2.2 z hz x (List.mem_singleton_self x)

/-- Translation of `insertAnt` at the unique leaf into `insertFormula` on `lastAnt`. -/
theorem toLNS_insertAnt_leaf {S : TreeSequent Atm Lab} (hL : S.IsLine) {x : Lab}
    (hxLeaf : S.IsLeaf x) (φ : Formula Atm) :
    (S.insertAnt x hxLeaf.1 φ).toLNS ((S.isLine_insertAnt_iff x hxLeaf.1 φ).mpr hL) =
      ⟨(S.toLNS hL).prefixComps, insertFormula φ (S.toLNS hL).lastAnt, (S.toLNS hL).lastCon⟩ := by
  set S' := S.insertAnt x hxLeaf.1 φ; set hL' := (S.isLine_insertAnt_iff x hxLeaf.1 φ).mpr hL
  obtain ⟨hleaf_eq, hwalk_eq⟩ :=
    lineWalk_eq_of_rel_eq_of_labels_eq hL' hL rfl (S.labels_insertAnt x hxLeaf.1 φ)
  have hx_eq : x = S.uniqueLeaf hL := (S.isLeaf_iff_eq_uniqueLeaf hL).mp hxLeaf
  refine LinearNestedSequent.ext ?_
    (by rw [S'.lastAnt_toLNS hL', S.lastAnt_toLNS hL, hleaf_eq, ← hx_eq]; ext ψ; simp [S'])
    (by rw [S'.lastCon_toLNS hL', S.lastCon_toLNS hL, hleaf_eq]; rfl)
  change (S'.lineWalk hL').dropLast.map _ = (S.lineWalk hL).dropLast.map _
  rw [hwalk_eq]; refine List.map_congr_left fun z hz ↦ Prod.ext ?_ rfl
  ext ψ; simp [mem_dropLast_lineWalk_ne_leaf hL hxLeaf hz]

/-- Translation of `insertCon` at the unique leaf into `insertFormula` on `lastCon`. -/
theorem toLNS_insertCon_leaf {S : TreeSequent Atm Lab} (hL : S.IsLine) {x : Lab}
    (hxLeaf : S.IsLeaf x) (φ : Formula Atm) :
    (S.insertCon x hxLeaf.1 φ).toLNS ((S.isLine_insertCon_iff x hxLeaf.1 φ).mpr hL) =
      ⟨(S.toLNS hL).prefixComps, (S.toLNS hL).lastAnt, insertFormula φ (S.toLNS hL).lastCon⟩ := by
  set S' := S.insertCon x hxLeaf.1 φ; set hL' := (S.isLine_insertCon_iff x hxLeaf.1 φ).mpr hL
  obtain ⟨hleaf_eq, hwalk_eq⟩ :=
    lineWalk_eq_of_rel_eq_of_labels_eq hL' hL rfl (S.labels_insertCon x hxLeaf.1 φ)
  have hx_eq : x = S.uniqueLeaf hL := (S.isLeaf_iff_eq_uniqueLeaf hL).mp hxLeaf
  refine LinearNestedSequent.ext ?_
    (by rw [S'.lastAnt_toLNS hL', S.lastAnt_toLNS hL, hleaf_eq]; rfl)
    (by rw [S'.lastCon_toLNS hL', S.lastCon_toLNS hL, hleaf_eq, ← hx_eq]; ext ψ; simp [S'])
  change (S'.lineWalk hL').dropLast.map _ = (S.lineWalk hL).dropLast.map _
  rw [hwalk_eq]; refine List.map_congr_left fun z hz ↦ Prod.ext rfl ?_
  ext ψ; simp [mem_dropLast_lineWalk_ne_leaf hL hxLeaf hz]

/-- Monotonicity of `TreeSequent.toLNS` under relation-preserving tree sequent inclusion. -/
theorem toLNS_weakening_of_subset {S₁ S₂ : TreeSequent Atm Lab} (hL₁ : S₁.IsLine)
    (hL₂ : S₂.IsLine) (hrel : S₁.rel = S₂.rel) (hant : S₁.ant ⊆ S₂.ant)
    (hcon : S₁.con ⊆ S₂.con) : (S₁.toLNS hL₁).IsWeakeningOf (S₂.toLNS hL₂) := by
  obtain ⟨hleaf, hwalk_eq⟩ := lineWalk_eq_of_rel_eq_of_labels_eq hL₁ hL₂ hrel
    (TreeSequent.labels_eq_of_rel_eq_of_subset hrel hant hcon)
  have hA : ∀ x : Lab, slice S₁.ant x ⊆ slice S₂.ant x := fun _ _ h ↦
    mem_slice_iff.mpr (hant (mem_slice_iff.mp h))
  have hC : ∀ x : Lab, slice S₁.con x ⊆ slice S₂.con x := fun _ _ h ↦
    mem_slice_iff.mpr (hcon (mem_slice_iff.mp h))
  refine ⟨?_, by rw [S₁.lastAnt_toLNS hL₁, S₂.lastAnt_toLNS hL₂, hleaf]; exact hA _,
    by rw [S₁.lastCon_toLNS hL₁, S₂.lastCon_toLNS hL₂, hleaf]; exact hC _⟩
  change List.Forall₂ _ ((S₁.lineWalk hL₁).dropLast.map _) ((S₂.lineWalk hL₂).dropLast.map _)
  rw [hwalk_eq, List.forall₂_iff_get]
  exact ⟨by simp, fun i _ _ ↦ by
    simp only [List.get_eq_getElem, List.getElem_map]; exact ⟨hA _, hC _⟩⟩

/-- Translation of `extendBoxDB` on a line tree sequent into `LinearNestedSequent.snoc`. -/
theorem toLNS_extendBoxDB {S : TreeSequent Atm Lab} (hL : S.IsLine) {x y : Lab}
    (hxLeaf : S.IsLeaf x) (hy : y ∉ S.labels) (φ : Formula Atm) :
    (S.extendBoxDB x y hxLeaf.1 hy φ).toLNS (hL.extendBoxDB hxLeaf hy φ) =
      (S.toLNS hL).snoc {φ.box} {φ} := by
  set S' := S.extendBoxDB x y hxLeaf.1 hy φ; set hL' := hL.extendBoxDB hxLeaf hy φ
  have hleaf_x : x = S.uniqueLeaf hL := (S.isLeaf_iff_eq_uniqueLeaf hL).mp hxLeaf
  have hleaf_y : y = S'.uniqueLeaf hL' :=
    (S'.isLeaf_iff_eq_uniqueLeaf hL').mp (S.isLeaf_extendBoxDB_self x y hxLeaf.1 hy φ)
  have hwalk_eq : S'.lineWalk hL' = S.lineWalk hL ++ [y] := by
    have hw : IsRelWalk S'.rel S'.root (S'.uniqueLeaf hL') (S.lineWalk hL ++ [y]) := by
      rw [S.root_extendBoxDB x y hxLeaf.1 hy φ, ← hleaf_y]
      have h1 := (S.lineWalk_spec hL).mono (subset_insertEdge x y S.rel); rw [← hleaf_x] at h1
      exact h1.snoc (mem_insertEdge_self x y S.rel)
    exact ((S'.existsUnique_walk_from_root (S'.uniqueLeaf_isLeaf hL').1).choose_spec.2 _ hw).symm
  have hyA : ∀ ψ, (y, ψ) ∉ S.ant := fun _ h ↦ hy (S.mem_labels_of_mem_ant h)
  have hyC : ∀ ψ, (y, ψ) ∉ S.con := fun _ h ↦ hy (S.mem_labels_of_mem_con h)
  refine LinearNestedSequent.ext ?_
    (by rw [S'.lastAnt_toLNS hL', ← hleaf_y]; ext ψ; simp [S', hyA])
    (by rw [S'.lastCon_toLNS hL', ← hleaf_y]; ext ψ; simp [S', hyC])
  rw [LinearNestedSequent.prefixComps_snoc, S.toLNS_toList hL]
  change (S'.lineWalk hL').dropLast.map _ = (S.lineWalk hL).map _
  rw [show (S'.lineWalk hL').dropLast = S.lineWalk hL by simp [hwalk_eq]]
  refine List.map_congr_left fun z hz ↦ ?_
  have hzy : z ≠ y := fun h ↦ hy ((S.mem_lineWalk_iff hL).mp (h ▸ hz))
  ext1 <;> · ext ψ; simp [hzy]

/-- Rewrites `toLNS` after leaf `insertAnt` when `toLNS` splits as a `snoc`. -/
theorem toLNS_snoc_insertAnt {S : TreeSequent Atm Lab} (hL : S.IsLine) {y : Lab}
    (hyLeaf : S.IsLeaf y) {G₀ : LinearNestedSequent Atm} (ψ : Formula Atm)
    (hsnoc : S.toLNS hL =
      G₀.snoc (slice S.ant (S.uniqueLeaf hL)) (slice S.con (S.uniqueLeaf hL))) :
    (S.insertAnt y hyLeaf.1 ψ).toLNS ((S.isLine_insertAnt_iff y hyLeaf.1 ψ).mpr hL) =
      G₀.snoc (insertFormula ψ (slice S.ant (S.uniqueLeaf hL)))
        (slice S.con (S.uniqueLeaf hL)) := by
  rw [toLNS_insertAnt_leaf hL hyLeaf ψ, S.lastAnt_toLNS hL, S.lastCon_toLNS hL]
  exact LinearNestedSequent.ext (by simpa using congrArg LinearNestedSequent.prefixComps hsnoc)
    rfl rfl

end MutualTranslation

end Papers.arxiv_2606_03484
