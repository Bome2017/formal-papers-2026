module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zhengmao He, "The product of two Scott sober complete lattices is not always Scott sober",
arXiv:2609.39246 (2026), https://arxiv.org/abs/2609.39246. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2609_39246.Construction
public import Papers.arxiv_2609_39246.ScottSobrietyTransfer

/-!
# Diagonal Irreducible Relation and Non-Sobriety of $\Sigma(\Gamma P_1 \times \Gamma P_2)$

This module formalizes Lemma 4.12 and Theorem 4.13 of Zhengmao He, "The product of two Scott
sober complete lattices is not always Scott sober" (`arXiv:2609.39246`):

- **Lemma 4.12** (`isIrreducible_diagClosed_and_isClosed`): the diagonal downset
  $\Phi = \downarrow_{P_1 \times P_2} \{(a, a) \mid a \in \max(B)\}$ is an irreducible
  Scott-closed subset of $\Sigma(P_1 \times P_2)$, proved directly from the order structure of
  `BaseB`, `DcpoP1`, and `DcpoP2`.
- **Theorem 4.13** (`not_quasiSober_withScott_prod_gamma`): the Scott space
  $\Sigma(\Gamma P_1 \times \Gamma P_2)$ of the product of the Scott-closed set lattices is not
  sober, as the Scott closure of the image of $\Phi$ under the principal ideal map
  $(x, y) \mapsto (\downarrow_{P_1} x, \downarrow_{P_2} y)$ is irreducible and closed without a
  greatest element.

## Main declarations

- `Papers.arxiv_2609_39246.diagClosed`: the diagonal downset $\Phi \subseteq P_1 \times P_2$.
- `Papers.arxiv_2609_39246.isIrreducible_diagClosed_and_isClosed` (Lemma 4.12).
- `Papers.arxiv_2609_39246.principalIdealProd`: the principal ideal map
  $P_1 \times P_2 \to \Gamma P_1 \times \Gamma P_2$.
- `Papers.arxiv_2609_39246.diagClosedIdealSet`: the Scott-closed relation
  $\mathscr{H}_\Phi = \{(U, V) \in \Gamma P_1 \times \Gamma P_2 \mid U \times V \subseteq \Phi\}$.
- `Papers.arxiv_2609_39246.not_quasiSober_withScott_prod_gamma` (Theorem 4.13).

## Source correspondence

- `arXiv:2609.39246`
  `The_product_of_wo_Scott_sober_complete_lattices_is_not_always_Scott_sober_.tex`:
  Section "Main Results", Lemma 4.12 and Theorem 4.13 (compiled lines 1320–1356).

## Formalization Notes

None.
-/

public section

open Set TopologicalSpace Topology

namespace Papers.arxiv_2609_39246

/-! ### 1. The Diagonal Downset $\Phi \subseteq P_1 \times P_2$ -/

/-- The diagonal downset $\Phi = \downarrow_{P_1 \times P_2} \{(a, a) \mid a \in \max(B)\}$ in
`DcpoP1 × DcpoP2`. -/
@[expose] def diagClosed : Set (DcpoP1 × DcpoP2) :=
  {p | ∃ a : BaseB, a.val = .top ∧ p.1 ≤ DcpoP1.base a ∧ p.2 ≤ DcpoP2.base a}

/-- Unfolding equation for `diagClosed`. -/
theorem diagClosed_def :
    diagClosed = {p : DcpoP1 × DcpoP2 |
      ∃ a : BaseB, a.val = .top ∧ p.1 ≤ DcpoP1.base a ∧ p.2 ≤ DcpoP2.base a} :=
  rfl

/-- Membership characterization for `diagClosed`. -/
@[simp, grind =]
theorem mem_diagClosed_iff {p : DcpoP1 × DcpoP2} :
    p ∈ diagClosed ↔ ∃ a : BaseB, a.val = .top ∧ p.1 ≤ DcpoP1.base a ∧ p.2 ≤ DcpoP2.base a :=
  Iff.rfl

private lemma isLowerSet_diagClosed : IsLowerSet diagClosed := by
  rintro p₂ p₁ hp ⟨a, hatop, ha₁, ha₂⟩
  exact ⟨a, hatop, hp.1.trans ha₁, hp.2.trans ha₂⟩

private lemma not_top_fst_of_mem_diagClosed {y : DcpoP2} : (DcpoP1.top, y) ∉ diagClosed := by
  rintro ⟨a, _, ha₁, _⟩
  exact DcpoP1.not_top_le_base a ha₁

private lemma not_top_snd_of_mem_diagClosed {x : DcpoP1} : (x, DcpoP2.top) ∉ diagClosed := by
  rintro ⟨a, _, _, ha₂⟩
  exact DcpoP2.not_top_le_base a ha₂

/-! ### 2. Scott-Closedness of $\Phi$ in `DcpoP1 × DcpoP2` -/

private lemma isLUB_fst_of_isLUB_prod {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P × Q)} {u : P × Q} (hu : IsLUB D u) : IsLUB (Prod.fst '' D) u.1 := by
  refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hu.1 hp).1, fun b₁ hb₁ ↦ ?_⟩
  have hub : (b₁, u.2) ∈ upperBounds D := fun p hp ↦ ⟨hb₁ ⟨p, hp, rfl⟩, (hu.1 hp).2⟩
  exact (hu.2 hub).1

private lemma isLUB_snd_of_isLUB_prod {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P × Q)} {u : P × Q} (hu : IsLUB D u) : IsLUB (Prod.snd '' D) u.2 := by
  refine ⟨by rintro _ ⟨p, hp, rfl⟩; exact (hu.1 hp).2, fun b₂ hb₂ ↦ ?_⟩
  have hub : (u.1, b₂) ∈ upperBounds D := fun p hp ↦ ⟨(hu.1 hp).1, hb₂ ⟨p, hp, rfl⟩⟩
  exact (hu.2 hub).2

private lemma directedOn_fst_of_directedOn_prod {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P × Q)} (hDdir : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (Prod.fst '' D) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
  obtain ⟨p₃, hp₃, h₁, h₂⟩ := hDdir p₁ hp₁ p₂ hp₂
  exact ⟨p₃.1, ⟨p₃, hp₃, rfl⟩, h₁.1, h₂.1⟩

private lemma directedOn_snd_of_directedOn_prod {P Q : Type*} [Preorder P] [Preorder Q]
    {D : Set (P × Q)} (hDdir : DirectedOn (· ≤ ·) D) : DirectedOn (· ≤ ·) (Prod.snd '' D) := by
  rintro _ ⟨p₁, hp₁, rfl⟩ _ ⟨p₂, hp₂, rfl⟩
  obtain ⟨p₃, hp₃, h₁, h₂⟩ := hDdir p₁ hp₁ p₂ hp₂
  exact ⟨p₃.2, ⟨p₃, hp₃, rfl⟩, h₁.2, h₂.2⟩

private lemma fst_ne_top_of_isLUB_diagClosed {D : Set (DcpoP1 × DcpoP2)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) {u : DcpoP1 × DcpoP2} (hu : IsLUB D u)
    (hDsub : D ⊆ diagClosed) : u.1 ≠ DcpoP1.top := by
  intro hutop
  have h1ne : (Prod.fst '' D).Nonempty := hDne.image Prod.fst
  have h1dir : DirectedOn (· ≤ ·) (Prod.fst '' D) := directedOn_fst_of_directedOn_prod hDdir
  have h1lub : IsLUB (Prod.fst '' D) DcpoP1.top := hutop ▸ isLUB_fst_of_isLUB_prod hu
  have h1nog : ¬ ∃ g, IsGreatest (Prod.fst '' D) g := by
    rintro ⟨g, hgmem, hgmax⟩
    have hgtop : g = DcpoP1.top := (h1lub.unique ⟨hgmax, fun _ hb ↦ hb hgmem⟩).symm
    rcases hgmem with ⟨⟨x, y⟩, hpx, hxeq⟩
    have hx : x = DcpoP1.top := hxeq.trans hgtop
    exact not_top_fst_of_mem_diagClosed (hx ▸ hDsub hpx)
  rcases directedOn_no_greatest_p1 h1ne h1dir h1nog with
    ⟨_, m, n, _, _, _, _, hblub⟩ | ⟨h, _, hSinf, _, _⟩
  · exact absurd (h1lub.unique hblub) (by simp)
  · obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hDne
    have hbound : ∀ n ∈ {n : ℕ | DcpoP1.chain h n ∈ Prod.fst '' D},
        ∃ m ≥ n, y₀ ≤ DcpoP2.base (BaseB.topAt (h m) m) := by
      rintro n ⟨⟨x, y⟩, hxyD, hxeq⟩
      have hxn : x = DcpoP1.chain h n := hxeq
      obtain ⟨⟨x', y'⟩, hp'D, hle₀, hle₁⟩ := hDdir (x₀, y₀) hp₀ (x, y) hxyD
      obtain ⟨a, _, hxa, hya⟩ := hDsub hp'D
      have hchain_le : DcpoP1.chain h n ≤ DcpoP1.base a := hxn ▸ hle₁.1.trans hxa
      obtain ⟨m, hnm, rfl⟩ := (DcpoP1.chain_le_base_iff h n a).mp hchain_le
      exact ⟨m, hnm, hle₀.2.trans hya⟩
    cases y₀ with
    | top => exact not_top_snd_of_mem_diagClosed (hDsub hp₀)
    | chain g p k =>
      have hsub : {n : ℕ | DcpoP1.chain h n ∈ Prod.fst '' D} ⊆ Iic k := by
        intro n hn
        obtain ⟨m, hnm, hle⟩ := hbound n hn
        obtain ⟨r, _, heq⟩ := (DcpoP2.chain_le_base_iff g p k _).mp hle
        have hmk : m = k := (BaseB.topAt_inj.mp heq).2
        exact hmk ▸ hnm
      exact hSinf ((finite_le_nat k).subset hsub)
    | base b₀ =>
      have hsub : {n : ℕ | DcpoP1.chain h n ∈ Prod.fst '' D} ⊆ Iic (b₀.snd + 1) := by
        intro n hn
        obtain ⟨m, hnm, hle⟩ := hbound n hn
        exact hnm.trans (BaseB.le_snd_add_one_of_le hle)
      exact hSinf ((finite_le_nat (b₀.snd + 1)).subset hsub)

private lemma snd_ne_top_of_isLUB_diagClosed {D : Set (DcpoP1 × DcpoP2)} (hDne : D.Nonempty)
    (hDdir : DirectedOn (· ≤ ·) D) {u : DcpoP1 × DcpoP2} (hu : IsLUB D u)
    (hDsub : D ⊆ diagClosed) : u.2 ≠ DcpoP2.top := by
  intro hutop
  have h2ne : (Prod.snd '' D).Nonempty := hDne.image Prod.snd
  have h2dir : DirectedOn (· ≤ ·) (Prod.snd '' D) := directedOn_snd_of_directedOn_prod hDdir
  have h2lub : IsLUB (Prod.snd '' D) DcpoP2.top := hutop ▸ isLUB_snd_of_isLUB_prod hu
  have h2nog : ¬ ∃ g, IsGreatest (Prod.snd '' D) g := by
    rintro ⟨g, hgmem, hgmax⟩
    have hgtop : g = DcpoP2.top := (h2lub.unique ⟨hgmax, fun _ hb ↦ hb hgmem⟩).symm
    rcases hgmem with ⟨⟨x, y⟩, hpx, hyeq⟩
    have hy : y = DcpoP2.top := hyeq.trans hgtop
    exact not_top_snd_of_mem_diagClosed (hy ▸ hDsub hpx)
  rcases directedOn_no_greatest_p2 h2ne h2dir h2nog with
    ⟨_, m, n, _, _, _, _, hblub⟩ | ⟨g, k, _, hSinf, _, _⟩
  · exact absurd (h2lub.unique hblub) (by simp)
  · obtain ⟨⟨x₀, y₀⟩, hp₀⟩ := hDne
    have hbound : ∀ n ∈ {n : ℕ | DcpoP2.chain g n k ∈ Prod.snd '' D},
        ∃ m ≥ n, x₀ ≤ DcpoP1.base (BaseB.topAt (g.1 m) k) := by
      rintro n ⟨⟨x, y⟩, hxyD, hyeq⟩
      have hyn : y = DcpoP2.chain g n k := hyeq
      obtain ⟨⟨x', y'⟩, hp'D, hle₀, hle₁⟩ := hDdir (x₀, y₀) hp₀ (x, y) hxyD
      obtain ⟨a, _, hxa, hya⟩ := hDsub hp'D
      have hchain_le : DcpoP2.chain g n k ≤ DcpoP2.base a := hyn ▸ hle₁.2.trans hya
      obtain ⟨m, hnm, rfl⟩ := (DcpoP2.chain_le_base_iff g n k a).mp hchain_le
      exact ⟨m, hnm, hle₀.1.trans hxa⟩
    cases x₀ with
    | top => exact not_top_fst_of_mem_diagClosed (hDsub hp₀)
    | chain h p =>
      obtain ⟨n₀, hn₀⟩ := hSinf.nonempty
      obtain ⟨m₀, _, hle₀⟩ := hbound n₀ hn₀
      obtain ⟨r₀, _, heq₀⟩ := (DcpoP1.chain_le_base_iff h p _).mp hle₀
      have hkr₀ : k = r₀ := (BaseB.topAt_inj.mp heq₀).2
      have hgm₀ : g.1 m₀ = h k := hkr₀ ▸ (BaseB.topAt_inj.mp heq₀).1
      have hsub : {n : ℕ | DcpoP2.chain g n k ∈ Prod.snd '' D} ⊆ Iic m₀ := by
        intro n hn
        obtain ⟨m, hnm, hle⟩ := hbound n hn
        obtain ⟨r, _, heq⟩ := (DcpoP1.chain_le_base_iff h p _).mp hle
        have hkr : k = r := (BaseB.topAt_inj.mp heq).2
        have hgm : g.1 m = h k := hkr ▸ (BaseB.topAt_inj.mp heq).1
        have hmm₀ : m = m₀ := by
          by_contra hne
          exact disjoint_left.mp (disjoint_E hne) (g.2 m) (hgm ▸ hgm₀ ▸ g.2 m₀)
        exact hmm₀ ▸ hnm
      exact hSinf ((finite_le_nat m₀).subset hsub)
    | base b₀ =>
      let M : Set ℕ := {m : ℕ | b₀.fst ∈ E m} ∪
        match b₀.val with | .top => ∅ | .elem δ _ => {phi.symm δ}
      have hMfin : M.Finite := by
        refine Set.Finite.union ?_ ?_
        · by_cases hex : ∃ m₀, b₀.fst ∈ E m₀
          · obtain ⟨m₀, hm₀⟩ := hex
            refine (finite_singleton m₀).subset fun m hm ↦ ?_
            by_contra hne
            exact disjoint_left.mp (disjoint_E hne) hm hm₀
          · have hemp : {m : ℕ | b₀.fst ∈ E m} = ∅ := by
              ext m; exact ⟨fun hm ↦ absurd ⟨m, hm⟩ hex, False.elim⟩
            rw [hemp]; exact finite_empty
        · cases b₀.val with
          | top => exact finite_empty
          | elem δ _ => exact finite_singleton (phi.symm δ)
      have hsub : {n : ℕ | DcpoP2.chain g n k ∈ Prod.snd '' D} ⊆ ⋃ m ∈ M, Iic m := by
        intro n hn
        obtain ⟨m, hnm, hle⟩ := hbound n hn
        have hmM : m ∈ M := by
          rcases BaseB.le_topAt_iff.mp hle with ⟨hfst, _⟩ |
            ⟨δ, _, x, _, hb₀, hgm, _⟩ | ⟨δ, _, r, _, hb₀, hgm, _⟩ |
            ⟨δ, s, _, r, _, hb₀, hgm, _⟩
          · left; exact hfst ▸ g.2 m
          · right
            have hval : b₀.val = .elem δ (.word _) := congrArg BaseB.val hb₀
            rw [hval]
            have hmem : g.1 m ∈ E (phi.symm δ) := by
              rw [E_def, phi.apply_symm_apply]; exact hgm ▸ ⟨x, rfl⟩
            by_contra hne
            exact disjoint_left.mp (disjoint_E hne) (g.2 m) hmem
          · right
            have hval : b₀.val = .elem δ (.nat _) := congrArg BaseB.val hb₀
            rw [hval]
            have hmem : g.1 m ∈ E (phi.symm δ) := by
              rw [E_def, phi.apply_symm_apply]; exact hgm ▸ ⟨Word.single r, rfl⟩
            by_contra hne
            exact disjoint_left.mp (disjoint_E hne) (g.2 m) hmem
          · right
            have hval : b₀.val = .elem δ (.nat _) := congrArg BaseB.val hb₀
            rw [hval]
            have hmem : g.1 m ∈ E (phi.symm δ) := by
              rw [E_def, phi.apply_symm_apply]; exact hgm ▸ ⟨s.snoc r, rfl⟩
            by_contra hne
            exact disjoint_left.mp (disjoint_E hne) (g.2 m) hmem
        exact mem_biUnion hmM hnm
      exact hSinf ((hMfin.biUnion fun _ _ ↦ finite_le_nat _).subset hsub)

private lemma exists_gt_of_inf_nat {A : Set ℕ} (hA : A.Infinite) (N : ℕ) :
    ∃ k ∈ A, N < k := by
  by_contra! hbd
  exact hA ((finite_le_nat N).subset fun k hk ↦ hbd k hk)

private lemma length_le_wordCode (l : List ℕ) : l.length ≤ wordCode l := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton t a ih =>
    rw [List.length_append, List.length_singleton, wordCode_append_singleton]
    have hpair := Nat.left_le_pair (wordCode t) a
    omega

private lemma length_le_f (δ : Delta) (w : Word) : w.val.length ≤ f δ w := by
  rw [f_def]
  have h1 := length_le_wordCode w.val
  have h2 := Nat.right_le_pair (phi.symm δ) (wordCode w.val + δ.snd + 1)
  omega

private lemma letter_le_f_single (δ : Delta) (k : ℕ) : k ≤ f δ (Word.single k) := by
  rw [f_def, Word.val_single]
  have h0 : wordCode [k] = Nat.pair 0 k + 1 := wordCode_append_singleton [] k
  have h1 := Nat.right_le_pair 0 k
  have h2 := Nat.right_le_pair (phi.symm δ) (wordCode [k] + δ.snd + 1)
  omega

private lemma letter_le_f_snoc (δ : Delta) (s : Word) (k : ℕ) : k ≤ f δ (s.snoc k) := by
  rw [f_def, Word.val_snoc, wordCode_append_singleton]
  have h1 := Nat.right_le_pair (wordCode s.val) k
  have h2 := Nat.right_le_pair (phi.symm δ) (Nat.pair (wordCode s.val) k + 1 + δ.snd + 1)
  omega

private lemma word_single_ne_snoc' (r : ℕ) (s : Word) (r' : ℕ) : Word.single r ≠ s.snoc r' := by
  intro h
  have hlen := congrArg (fun w : Word ↦ w.val.length) h
  simp only [Word.val_single, Word.val_snoc, List.length_singleton, List.length_append] at hlen
  have : 0 < s.val.length := List.length_pos_iff.mpr s.ne_nil
  omega

private lemma baseB_le_topAt_of_nat_fiber (b₀ : BaseB) (m n : ℕ) (δ : Delta) :
    ∃ K : ℕ, ∀ (k : ℕ) (a : BaseB), K < k → a.val = .top →
      (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ≤ a → b₀ ≤ a → b₀ ≤ BaseB.topAt m n := by
  let K : ℕ := b₀.fst + match b₀.val with
    | .top => 0
    | .elem _ (.nat _) => 0
    | .elem _ (.word w) => w.val.head w.ne_nil + w.val.getLast w.ne_nil
  refine ⟨K, ?_⟩
  intro k a hKk hatop hba hb₀a
  have ha_eq : a = BaseB.topAt a.fst a.snd := BaseB.ext rfl rfl hatop
  rw [ha_eq] at hba hb₀a
  rcases BaseB.le_topAt_iff.mp hba with ⟨rfl, rfl⟩ |
    ⟨_, _, _, _, h0, _⟩ | ⟨_, _, r, hkr, h0, hfa, hna⟩ | ⟨_, s, _, r, hkr, h0, hfa, hna⟩
  · exact hb₀a
  · simp at h0
  · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0
    rcases h0 with ⟨rfl, _, rfl, rfl⟩
    simp only at hna
    have hb₀_le_K : b₀.fst ≤ K := Nat.le_add_right _ _
    have hrf : r ≤ a.fst := (letter_le_f_single δ r).trans hfa.symm.le
    have hgt : b₀.fst < a.fst := by omega
    rcases BaseB.le_topAt_iff.mp hb₀a with ⟨hfst, _⟩ |
      ⟨δ_y, w_y, x_y, hwx, hb₀, hfa_y, _⟩ | ⟨δ_y, j_y, r_y, _, hb₀, hfa_y, hna_y⟩ |
      ⟨_, s_y, _, r_y, _, _, hfa_y, _⟩
    · omega
    · obtain ⟨rfl, rfl⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      have hw_eq : w_y = Word.single r := Word.le_single_iff.mp hwx
      have hval : b₀.val = .elem δ (.word w_y) := congrArg BaseB.val hb₀
      have hK_eq : K = b₀.fst + (w_y.val.head w_y.ne_nil + w_y.val.getLast w_y.ne_nil) := by
        dsimp [K]
        rw [hval]
      have hhead : w_y.val.head w_y.ne_nil = r := by
        cases hw_eq; rfl
      omega
    · obtain ⟨rfl, _⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      have hsnd : b₀.snd = n := by omega
      rw [hb₀, hsnd]
      exact BaseB.le_of_val_le le_top
    · exact absurd (f_eq_f_iff.mp (hfa.symm.trans hfa_y)).2 (word_single_ne_snoc' r s_y r_y)
  · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0
    rcases h0 with ⟨rfl, _, rfl, rfl⟩
    simp only at hna
    have hb₀_le_K : b₀.fst ≤ K := Nat.le_add_right _ _
    have hrf : r ≤ a.fst := (letter_le_f_snoc δ s r).trans hfa.symm.le
    have hgt : b₀.fst < a.fst := by omega
    rcases BaseB.le_topAt_iff.mp hb₀a with ⟨hfst, _⟩ |
      ⟨δ_y, w_y, x_y, hwx, hb₀, hfa_y, hna_y⟩ | ⟨_, _, r_y, _, _, hfa_y, _⟩ |
      ⟨δ_y, s_y, j_y, r_y, _, hb₀, hfa_y, hna_y⟩
    · omega
    · obtain ⟨rfl, hx_eq⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      rw [← hx_eq] at hwx
      rcases Word.le_snoc_iff.mp hwx with hws | hweq
      · have hsnd : n = b₀.snd + 1 := by omega
        rw [hb₀, hsnd]
        exact (BaseB.rel2_lt b₀.snd hws).le
      · exfalso
        have hval : b₀.val = .elem δ (.word w_y) := congrArg BaseB.val hb₀
        have hK_eq : K = b₀.fst + (w_y.val.head w_y.ne_nil + w_y.val.getLast w_y.ne_nil) := by
          dsimp [K]
          rw [hval]
        have hlast : w_y.val.getLast w_y.ne_nil = r := by
          cases hweq; simp [Word.val_snoc]
        omega
    · exact absurd (f_eq_f_iff.mp (hfa.symm.trans hfa_y)).2.symm (word_single_ne_snoc' r_y s r)
    · obtain ⟨rfl, hsn⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      obtain ⟨rfl, _⟩ := Word.snoc_inj.mp hsn
      have hsnd : a.snd = n := by omega
      rw [hb₀, hsnd]
      exact BaseB.le_of_val_le le_top

private lemma baseB_le_topAt_of_word_fiber (b₀ : BaseB) (m n : ℕ) (δ : Delta) :
    ∃ L : ℕ, ∀ (w : Word) (a : BaseB), L < w.val.length → a.val = .top →
      (⟨m, n, .elem δ (.word w)⟩ : BaseB) ≤ a → b₀ ≤ a → b₀ ≤ BaseB.topAt m n := by
  refine ⟨b₀.fst + 1, fun w a hLw hatop hba hb₀a ↦ ?_⟩
  have ha_eq : a = BaseB.topAt a.fst a.snd := BaseB.ext rfl rfl hatop
  rw [ha_eq] at hba hb₀a
  rcases BaseB.le_topAt_iff.mp hba with ⟨rfl, rfl⟩ |
    ⟨_, _, x, hwx, h0, hfa, hna⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, h0, _⟩
  · exact hb₀a
  · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at h0
    rcases h0 with ⟨rfl, _, rfl, rfl⟩
    simp only at hna
    have hwx_len : w.val.length ≤ x.val.length := hwx.length_le
    have hxf : x.val.length ≤ a.fst := (length_le_f δ x).trans hfa.symm.le
    have hgt : b₀.fst + 1 < a.fst := by omega
    rcases BaseB.le_topAt_iff.mp hb₀a with ⟨hfst, _⟩ |
      ⟨δ_y, w_y, x_y, _, hb₀, hfa_y, hna_y⟩ | ⟨_, _, r_y, _, _, hfa_y, _⟩ |
      ⟨_, s_y, _, r_y, _, hb₀, hfa_y, _⟩
    · omega
    · obtain ⟨rfl, _⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      have hsnd : b₀.snd = n := by omega
      rw [hb₀, hsnd]
      exact BaseB.le_of_val_le le_top
    · obtain ⟨_, hx_eq⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      have hx_len : x.val.length = 1 := by
        rw [hx_eq, Word.val_single, List.length_singleton]
      omega
    · obtain ⟨rfl, hx_eq⟩ := f_eq_f_iff.mp (hfa.symm.trans hfa_y)
      have hx_len : x.val.length = s_y.val.length + 1 := by
        rw [hx_eq, Word.val_snoc, List.length_append, List.length_singleton]
      have hfst_b₀ : b₀.fst = f δ s_y := congrArg BaseB.fst hb₀
      have hsy_len : s_y.val.length ≤ b₀.fst := (length_le_f δ s_y).trans hfst_b₀.symm.le
      omega
  · simp at h0
  · simp at h0

private lemma p2_le_topAt_of_nat_fiber {y : DcpoP2} (hy : ∃ x, (x, y) ∈ diagClosed)
    (m n : ℕ) (δ : Delta) :
    ∃ K : ℕ, ∀ (k : ℕ) (a : BaseB), K < k → a.val = .top →
      (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ≤ a → y ≤ DcpoP2.base a →
      y ≤ DcpoP2.base (BaseB.topAt m n) := by
  cases y with
  | top => exact absurd hy.choose_spec not_top_snd_of_mem_diagClosed
  | chain g p q =>
    refine ⟨g.1 (phi.symm δ), fun k a hKk hatop hba hya ↦ ?_⟩
    have ha_eq : a = BaseB.topAt a.fst a.snd := BaseB.ext rfl rfl hatop
    rw [ha_eq] at hba hya
    obtain ⟨r, _, heq⟩ := (DcpoP2.chain_le_base_iff g p q _).mp hya
    have hfst : a.fst = g.1 r := (BaseB.topAt_inj.mp heq).1
    rcases BaseB.le_topAt_iff.mp hba with ⟨rfl, rfl⟩ |
      ⟨_, _, _, _, h0, _⟩ | ⟨_, _, r', hkr', h0, hfa, _⟩ | ⟨_, s, _, r', hkr', h0, hfa, _⟩
    · exact ha_eq ▸ hya
    · simp at h0
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0
      rcases h0 with ⟨rfl, _, rfl, rfl⟩
      have hmem : a.fst ∈ E (phi.symm δ) := by
        rw [E_def, phi.apply_symm_apply]; exact hfa ▸ ⟨Word.single r', rfl⟩
      have hr : r = phi.symm δ := by
        by_contra hne
        exact disjoint_left.mp (disjoint_E hne) (hfst ▸ g.2 r) hmem
      have hle : k ≤ g.1 (phi.symm δ) :=
        hkr'.trans
          ((letter_le_f_single δ r').trans (hfa.symm.trans (hfst.trans (congrArg g.1 hr))).le)
      omega
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0
      rcases h0 with ⟨rfl, _, rfl, rfl⟩
      have hmem : a.fst ∈ E (phi.symm δ) := by
        rw [E_def, phi.apply_symm_apply]; exact hfa ▸ ⟨s.snoc r', rfl⟩
      have hr : r = phi.symm δ := by
        by_contra hne
        exact disjoint_left.mp (disjoint_E hne) (hfst ▸ g.2 r) hmem
      have hle : k ≤ g.1 (phi.symm δ) :=
        hkr'.trans
          ((letter_le_f_snoc δ s r').trans (hfa.symm.trans (hfst.trans (congrArg g.1 hr))).le)
      omega
  | base b₀ =>
    obtain ⟨K, hK⟩ := baseB_le_topAt_of_nat_fiber b₀ m n δ
    exact ⟨K, fun k a hKk hatop hba hya ↦ hK k a hKk hatop hba hya⟩

private lemma p2_le_topAt_of_word_fiber {y : DcpoP2} (hy : ∃ x, (x, y) ∈ diagClosed)
    (m n : ℕ) (δ : Delta) :
    ∃ L : ℕ, ∀ (w : Word) (a : BaseB), L < w.val.length → a.val = .top →
      (⟨m, n, .elem δ (.word w)⟩ : BaseB) ≤ a → y ≤ DcpoP2.base a →
      y ≤ DcpoP2.base (BaseB.topAt m n) := by
  cases y with
  | top => exact absurd hy.choose_spec not_top_snd_of_mem_diagClosed
  | chain g p q =>
    refine ⟨g.1 (phi.symm δ), fun w a hLw hatop hba hya ↦ ?_⟩
    have ha_eq : a = BaseB.topAt a.fst a.snd := BaseB.ext rfl rfl hatop
    rw [ha_eq] at hba hya
    obtain ⟨r, _, heq⟩ := (DcpoP2.chain_le_base_iff g p q _).mp hya
    have hfst : a.fst = g.1 r := (BaseB.topAt_inj.mp heq).1
    rcases BaseB.le_topAt_iff.mp hba with ⟨rfl, rfl⟩ |
      ⟨_, _, x, hwx, h0, hfa, _⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, h0, _⟩
    · exact ha_eq ▸ hya
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at h0
      rcases h0 with ⟨rfl, _, rfl, rfl⟩
      have hmem : a.fst ∈ E (phi.symm δ) := by
        rw [E_def, phi.apply_symm_apply]; exact hfa ▸ ⟨x, rfl⟩
      have hr : r = phi.symm δ := by
        by_contra hne
        exact disjoint_left.mp (disjoint_E hne) (hfst ▸ g.2 r) hmem
      have hle : w.val.length ≤ g.1 (phi.symm δ) :=
        hwx.length_le.trans
          ((length_le_f δ x).trans (hfa.symm.trans (hfst.trans (congrArg g.1 hr))).le)
      omega
    · simp at h0
    · simp at h0
  | base b₀ =>
    obtain ⟨L, hL⟩ := baseB_le_topAt_of_word_fiber b₀ m n δ
    exact ⟨L, fun w a hLw hatop hba hya ↦ hL w a hLw hatop hba hya⟩

private lemma p1_le_topAt_of_nat_fiber {x : DcpoP1} (hx : ∃ y, (x, y) ∈ diagClosed)
    (m n : ℕ) (δ : Delta) :
    ∃ K : ℕ, ∀ (k : ℕ) (a : BaseB), K < k → a.val = .top →
      (⟨m, n, .elem δ (.nat k)⟩ : BaseB) ≤ a → x ≤ DcpoP1.base a →
      x ≤ DcpoP1.base (BaseB.topAt m n) := by
  cases x with
  | top => exact absurd hx.choose_spec not_top_fst_of_mem_diagClosed
  | chain h p =>
    refine ⟨h n + h (n + 1), fun k a hKk hatop hba hxa ↦ ?_⟩
    have ha_eq : a = BaseB.topAt a.fst a.snd := BaseB.ext rfl rfl hatop
    rw [ha_eq] at hba hxa
    obtain ⟨r, _, heq⟩ := (DcpoP1.chain_le_base_iff h p _).mp hxa
    have hfst : a.fst = h r := (BaseB.topAt_inj.mp heq).1
    have hsnd : a.snd = r := (BaseB.topAt_inj.mp heq).2
    rcases BaseB.le_topAt_iff.mp hba with ⟨rfl, rfl⟩ |
      ⟨_, _, _, _, h0, _⟩ | ⟨_, _, r', hkr', h0, hfa, hna⟩ | ⟨_, s, _, r', hkr', h0, hfa, hna⟩
    · exact ha_eq ▸ hxa
    · simp at h0
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0
      rcases h0 with ⟨rfl, _, rfl, rfl⟩
      have hr : r = n + 1 := hsnd.symm.trans hna
      have hle : k ≤ h (n + 1) :=
        hkr'.trans
          ((letter_le_f_single δ r').trans (hfa.symm.trans (hfst.trans (congrArg h hr))).le)
      omega
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.nat.injEq] at h0
      rcases h0 with ⟨rfl, _, rfl, rfl⟩
      have hr : r = n := hsnd.symm.trans hna.symm
      have hle : k ≤ h n :=
        hkr'.trans
          ((letter_le_f_snoc δ s r').trans (hfa.symm.trans (hfst.trans (congrArg h hr))).le)
      omega
  | base b₀ =>
    obtain ⟨K, hK⟩ := baseB_le_topAt_of_nat_fiber b₀ m n δ
    exact ⟨K, fun k a hKk hatop hba hxa ↦ hK k a hKk hatop hba hxa⟩

private lemma p1_le_topAt_of_word_fiber {x : DcpoP1} (hx : ∃ y, (x, y) ∈ diagClosed)
    (m n : ℕ) (δ : Delta) :
    ∃ L : ℕ, ∀ (w : Word) (a : BaseB), L < w.val.length → a.val = .top →
      (⟨m, n, .elem δ (.word w)⟩ : BaseB) ≤ a → x ≤ DcpoP1.base a →
      x ≤ DcpoP1.base (BaseB.topAt m n) := by
  cases x with
  | top => exact absurd hx.choose_spec not_top_fst_of_mem_diagClosed
  | chain h p =>
    refine ⟨h (n + 1), fun w a hLw hatop hba hxa ↦ ?_⟩
    have ha_eq : a = BaseB.topAt a.fst a.snd := BaseB.ext rfl rfl hatop
    rw [ha_eq] at hba hxa
    obtain ⟨r, _, heq⟩ := (DcpoP1.chain_le_base_iff h p _).mp hxa
    have hfst : a.fst = h r := (BaseB.topAt_inj.mp heq).1
    have hsnd : a.snd = r := (BaseB.topAt_inj.mp heq).2
    rcases BaseB.le_topAt_iff.mp hba with ⟨rfl, rfl⟩ |
      ⟨_, _, z, hwz, h0, hfa, hna⟩ | ⟨_, _, _, _, h0, _⟩ | ⟨_, _, _, _, _, h0, _⟩
    · exact ha_eq ▸ hxa
    · simp only [BaseB.mk.injEq, BaseL.elem.injEq, BaseM.word.injEq] at h0
      rcases h0 with ⟨rfl, _, rfl, rfl⟩
      have hr : r = n + 1 := hsnd.symm.trans hna
      have hle : w.val.length ≤ h (n + 1) :=
        hwz.length_le.trans
          ((length_le_f δ z).trans (hfa.symm.trans (hfst.trans (congrArg h hr))).le)
      omega
    · simp at h0
    · simp at h0
  | base b₀ =>
    obtain ⟨L, hL⟩ := baseB_le_topAt_of_word_fiber b₀ m n δ
    exact ⟨L, fun w a hLw hatop hba hxa ↦ hL w a hLw hatop hba hxa⟩

private lemma dirSupClosed_diagClosed :
    ∀ ⦃D : Set (DcpoP1 × DcpoP2)⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
      ∀ ⦃u : DcpoP1 × DcpoP2⦄, IsLUB D u → D ⊆ diagClosed → u ∈ diagClosed := by
  intro D hDne hDdir u hu hDsub
  by_cases hg : ∃ g, IsGreatest D g
  · obtain ⟨g, hgmem, hgmax⟩ := hg
    have hug : u = g := hu.unique ⟨hgmax, fun _ hb ↦ hb hgmem⟩
    exact hug ▸ hDsub hgmem
  · have hu1_ne : u.1 ≠ DcpoP1.top := fst_ne_top_of_isLUB_diagClosed hDne hDdir hu hDsub
    have hu2_ne : u.2 ≠ DcpoP2.top := snd_ne_top_of_isLUB_diagClosed hDne hDdir hu hDsub
    have hnot_both : ¬ ((∃ g₁, IsGreatest (Prod.fst '' D) g₁) ∧
        (∃ g₂, IsGreatest (Prod.snd '' D) g₂)) := by
      rintro ⟨⟨g₁, ⟨⟨x₁, y₁⟩, hp₁, rfl⟩, hg₁max⟩, ⟨g₂, ⟨⟨x₂, y₂⟩, hp₂, rfl⟩, hg₂max⟩⟩
      obtain ⟨⟨x₃, y₃⟩, hp₃, hle₁, hle₂⟩ := hDdir (x₁, y₁) hp₁ (x₂, y₂) hp₂
      have hx₃ : x₃ = x₁ := le_antisymm (hg₁max ⟨(x₃, y₃), hp₃, rfl⟩) hle₁.1
      have hy₃ : y₃ = y₂ := le_antisymm (hg₂max ⟨(x₃, y₃), hp₃, rfl⟩) hle₂.2
      refine hg ⟨(x₁, y₂), hx₃ ▸ hy₃ ▸ hp₃, fun p hp ↦ ?_⟩
      exact ⟨hg₁max ⟨p, hp, rfl⟩, hg₂max ⟨p, hp, rfl⟩⟩
    by_cases hg₁ : ∃ g₁, IsGreatest (Prod.fst '' D) g₁
    · have hg₂ : ¬ ∃ g₂, IsGreatest (Prod.snd '' D) g₂ := fun h2 ↦ hnot_both ⟨hg₁, h2⟩
      have h2ne : (Prod.snd '' D).Nonempty := hDne.image Prod.snd
      have h2dir : DirectedOn (· ≤ ·) (Prod.snd '' D) := directedOn_snd_of_directedOn_prod hDdir
      have h2lub : IsLUB (Prod.snd '' D) u.2 := isLUB_snd_of_isLUB_prod hu
      rcases directedOn_no_greatest_p2 h2ne h2dir hg₂ with
        ⟨D_B, m, n, hDBne, hDBdir, hD2eq, hBLUB, hblub⟩ | ⟨_, _, _, _, htoplub, _⟩
      · have hu2 : u.2 = DcpoP2.base (BaseB.topAt m n) := h2lub.unique hblub
        have hDBnog : ¬ ∃ g, IsGreatest D_B g := by
          rintro ⟨g, hgDB, hgmax⟩
          refine hg₂ ⟨DcpoP2.base g, ?_, fun y hy ↦ ?_⟩
          · rw [hD2eq]; exact ⟨g, hgDB, rfl⟩
          · rw [hD2eq] at hy; obtain ⟨b, hbDB, rfl⟩ := hy; exact hgmax hbDB
        obtain ⟨m', n', δ, hfib, hBLUB', _⟩ := directedOn_no_greatest_baseB hDBne hDBdir hDBnog
        obtain ⟨rfl, rfl⟩ := BaseB.topAt_inj.mp (hBLUB'.unique hBLUB)
        have hu1_le : u.1 ≤ DcpoP1.base (BaseB.topAt m' n') := by
          refine (isLUB_fst_of_isLUB_prod hu).2 ?_
          rintro _ ⟨⟨x, y⟩, hxyD, rfl⟩
          have hx : ∃ y', (x, y') ∈ diagClosed := ⟨y, hDsub hxyD⟩
          rcases hfib with ⟨hsub, hinf⟩ | ⟨hsub, _, hunb⟩
          · obtain ⟨K, hK⟩ := p1_le_topAt_of_nat_fiber hx m' n' δ
            obtain ⟨k, hkS, hKk⟩ := exists_gt_of_inf_nat hinf K
            have hkD2 : DcpoP2.base ⟨m', n', .elem δ (.nat k)⟩ ∈ Prod.snd '' D := by
              rw [hD2eq]; exact ⟨_, hkS, rfl⟩
            obtain ⟨⟨x_b, _⟩, hbD, hyeq⟩ := hkD2
            obtain ⟨⟨x', y'⟩, hp'D, hle₀, hle₁⟩ := hDdir (x, y) hxyD (x_b, _) hbD
            obtain ⟨a, hatop, hxa, hya⟩ := hDsub hp'D
            have hba : (⟨m', n', .elem δ (.nat k)⟩ : BaseB) ≤ a :=
              (DcpoP2.base_le_base_iff _ _).mp (hyeq ▸ hle₁.2.trans hya)
            exact hK k a hKk hatop hba (hle₀.1.trans hxa)
          · obtain ⟨L, hL⟩ := p1_le_topAt_of_word_fiber hx m' n' δ
            obtain ⟨w, hwW, hLw⟩ := hunb L
            have hwD2 : DcpoP2.base ⟨m', n', .elem δ (.word w)⟩ ∈ Prod.snd '' D := by
              rw [hD2eq]; exact ⟨_, hwW, rfl⟩
            obtain ⟨⟨x_b, _⟩, hbD, hyeq⟩ := hwD2
            obtain ⟨⟨x', y'⟩, hp'D, hle₀, hle₁⟩ := hDdir (x, y) hxyD (x_b, _) hbD
            obtain ⟨a, hatop, hxa, hya⟩ := hDsub hp'D
            have hba : (⟨m', n', .elem δ (.word w)⟩ : BaseB) ≤ a :=
              (DcpoP2.base_le_base_iff _ _).mp (hyeq ▸ hle₁.2.trans hya)
            exact hL w a hLw hatop hba (hle₀.1.trans hxa)
        exact ⟨BaseB.topAt m' n', rfl, hu1_le, hu2 ▸ le_rfl⟩
      · exact absurd (h2lub.unique htoplub) hu2_ne
    · have h1ne : (Prod.fst '' D).Nonempty := hDne.image Prod.fst
      have h1dir : DirectedOn (· ≤ ·) (Prod.fst '' D) := directedOn_fst_of_directedOn_prod hDdir
      have h1lub : IsLUB (Prod.fst '' D) u.1 := isLUB_fst_of_isLUB_prod hu
      rcases directedOn_no_greatest_p1 h1ne h1dir hg₁ with
        ⟨D_B, m, n, hDBne, hDBdir, hD1eq, hBLUB, hblub⟩ | ⟨_, _, _, htoplub, _⟩
      · have hu1 : u.1 = DcpoP1.base (BaseB.topAt m n) := h1lub.unique hblub
        have hDBnog : ¬ ∃ g, IsGreatest D_B g := by
          rintro ⟨g, hgDB, hgmax⟩
          refine hg₁ ⟨DcpoP1.base g, ?_, fun x hx ↦ ?_⟩
          · rw [hD1eq]; exact ⟨g, hgDB, rfl⟩
          · rw [hD1eq] at hx; obtain ⟨b, hbDB, rfl⟩ := hx; exact hgmax hbDB
        obtain ⟨m', n', δ, hfib, hBLUB', _⟩ := directedOn_no_greatest_baseB hDBne hDBdir hDBnog
        obtain ⟨rfl, rfl⟩ := BaseB.topAt_inj.mp (hBLUB'.unique hBLUB)
        have hu2_le : u.2 ≤ DcpoP2.base (BaseB.topAt m' n') := by
          refine (isLUB_snd_of_isLUB_prod hu).2 ?_
          rintro _ ⟨⟨x, y⟩, hxyD, rfl⟩
          have hy : ∃ x', (x', y) ∈ diagClosed := ⟨x, hDsub hxyD⟩
          rcases hfib with ⟨hsub, hinf⟩ | ⟨hsub, _, hunb⟩
          · obtain ⟨K, hK⟩ := p2_le_topAt_of_nat_fiber hy m' n' δ
            obtain ⟨k, hkS, hKk⟩ := exists_gt_of_inf_nat hinf K
            have hkD1 : DcpoP1.base ⟨m', n', .elem δ (.nat k)⟩ ∈ Prod.fst '' D := by
              rw [hD1eq]; exact ⟨_, hkS, rfl⟩
            obtain ⟨⟨_, y_b⟩, hbD, hxeq⟩ := hkD1
            obtain ⟨⟨x', y'⟩, hp'D, hle₀, hle₁⟩ := hDdir (x, y) hxyD (_, y_b) hbD
            obtain ⟨a, hatop, hxa, hya⟩ := hDsub hp'D
            have hba : (⟨m', n', .elem δ (.nat k)⟩ : BaseB) ≤ a :=
              (DcpoP1.base_le_base_iff _ _).mp (hxeq ▸ hle₁.1.trans hxa)
            exact hK k a hKk hatop hba (hle₀.2.trans hya)
          · obtain ⟨L, hL⟩ := p2_le_topAt_of_word_fiber hy m' n' δ
            obtain ⟨w, hwW, hLw⟩ := hunb L
            have hwD1 : DcpoP1.base ⟨m', n', .elem δ (.word w)⟩ ∈ Prod.fst '' D := by
              rw [hD1eq]; exact ⟨_, hwW, rfl⟩
            obtain ⟨⟨_, y_b⟩, hbD, hxeq⟩ := hwD1
            obtain ⟨⟨x', y'⟩, hp'D, hle₀, hle₁⟩ := hDdir (x, y) hxyD (_, y_b) hbD
            obtain ⟨a, hatop, hxa, hya⟩ := hDsub hp'D
            have hba : (⟨m', n', .elem δ (.word w)⟩ : BaseB) ≤ a :=
              (DcpoP1.base_le_base_iff _ _).mp (hxeq ▸ hle₁.1.trans hxa)
            exact hL w a hLw hatop hba (hle₀.2.trans hya)
        exact ⟨BaseB.topAt m' n', rfl, hu1 ▸ le_rfl, hu2_le⟩
      · exact absurd (h1lub.unique htoplub) hu1_ne

private lemma isClosed_withScott_diagClosed :
    IsClosed (WithScott.toScott '' diagClosed) := by
  rw [isClosed_withScott_iff]
  have hpre : WithScott.toScott ⁻¹' (WithScott.toScott '' diagClosed) = diagClosed := by
    ext p; simp
  rw [hpre]
  exact ⟨isLowerSet_diagClosed, dirSupClosed_diagClosed⟩

/-! ### 3. Irreducibility of $\Phi$ in $\Sigma(P_1 \times P_2)$ (Lemma 4.12) -/

private def diagBase (b : BaseB) : DcpoP1 × DcpoP2 :=
  (DcpoP1.base b, DcpoP2.base b)

private lemma diagBase_monotone : Monotone diagBase :=
  fun _ _ h ↦ ⟨h, h⟩

private lemma isLUB_diagBase_of_isLUB {D : Set BaseB} (hDne : D.Nonempty) {u : BaseB}
    (hu : IsLUB D u) : IsLUB (diagBase '' D) (diagBase u) := by
  refine ⟨by rintro _ ⟨b, hb, rfl⟩; exact diagBase_monotone (hu.1 hb), ?_⟩
  rintro ⟨b₁, b₂⟩ hb
  have hb₁ : IsLUB (DcpoP1.base '' D) (DcpoP1.base u) := (base_isLUB_iff hDne).mpr hu
  have hb₂ : IsLUB (DcpoP2.base '' D) (DcpoP2.base u) := (base_isLUB_iff_p2 hDne).mpr hu
  exact ⟨hb₁.2 (by rintro _ ⟨b, hbD, rfl⟩; exact (hb ⟨b, hbD, rfl⟩).1),
    hb₂.2 (by rintro _ ⟨b, hbD, rfl⟩; exact (hb ⟨b, hbD, rfl⟩).2)⟩

private lemma isLUB_natChain (m k : ℕ) (δ : Delta) :
    IsLUB (range fun j : ℕ ↦ (⟨m, k, .elem δ (.nat j)⟩ : BaseB)) (BaseB.topAt m k) := by
  let D : Set BaseB := range fun j : ℕ ↦ (⟨m, k, .elem δ (.nat j)⟩ : BaseB)
  have hDne : D.Nonempty := ⟨⟨m, k, .elem δ (.nat 0)⟩, 0, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
    refine ⟨⟨m, k, .elem δ (.nat (max j₁ j₂))⟩, ⟨max j₁ j₂, rfl⟩, ?_, ?_⟩
    · exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr ⟨rfl, le_max_left j₁ j₂⟩)
    · exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr ⟨rfl, le_max_right j₁ j₂⟩)
  have hDnog : ¬ ∃ g, IsGreatest D g := by
    rintro ⟨_, ⟨j, rfl⟩, hgmax⟩
    have hle := hgmax ⟨j + 1, rfl⟩
    have hval := (BaseL.elem_le_elem_iff _ _ _ _).mp (BaseB.le_of_val_ne_top hle (by simp)).2.2
    have hnat : j + 1 ≤ j := hval.2
    omega
  obtain ⟨m', n', _, _, hLUB, _⟩ := directedOn_no_greatest_baseB hDne hDdir hDnog
  have hub : BaseB.topAt m k ∈ upperBounds D := by
    rintro _ ⟨j, rfl⟩; exact BaseB.le_of_val_le le_top
  have heq : BaseB.topAt m k = BaseB.topAt m' n' := BaseB.topAt_le_iff.mp (hLUB.2 hub)
  exact heq ▸ hLUB

private lemma isLUB_wordChain (m k : ℕ) (δ : Delta) {wSeq : ℕ → Word} (hmono : StrictMono wSeq) :
    IsLUB (range fun n : ℕ ↦ (⟨m, k, .elem δ (.word (wSeq n))⟩ : BaseB)) (BaseB.topAt m k) := by
  let D : Set BaseB := range fun n : ℕ ↦ (⟨m, k, .elem δ (.word (wSeq n))⟩ : BaseB)
  have hDne : D.Nonempty := ⟨⟨m, k, .elem δ (.word (wSeq 0))⟩, 0, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    refine ⟨⟨m, k, .elem δ (.word (wSeq (max n₁ n₂)))⟩, ⟨max n₁ n₂, rfl⟩, ?_, ?_⟩
    · exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, hmono.monotone (le_max_left n₁ n₂)⟩)
    · exact BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, hmono.monotone (le_max_right n₁ n₂)⟩)
  have hDnog : ¬ ∃ g, IsGreatest D g := by
    rintro ⟨_, ⟨n, rfl⟩, hgmax⟩
    have hle := hgmax ⟨n + 1, rfl⟩
    have hval := (BaseL.elem_le_elem_iff _ _ _ _).mp (BaseB.le_of_val_ne_top hle (by simp)).2.2
    exact (hmono (Nat.lt_succ_self n)).not_ge hval.2
  obtain ⟨m', n', _, _, hLUB, _⟩ := directedOn_no_greatest_baseB hDne hDdir hDnog
  have hub : BaseB.topAt m k ∈ upperBounds D := by
    rintro _ ⟨n, rfl⟩; exact BaseB.le_of_val_le le_top
  have heq : BaseB.topAt m k = BaseB.topAt m' n' := BaseB.topAt_le_iff.mp (hLUB.2 hub)
  exact heq ▸ hLUB

private lemma step_level_of_mem_scottOpen {V : Set (DcpoP1 × DcpoP2)}
    (hV : IsOpen[scott (DcpoP1 × DcpoP2) univ] V) {m k : ℕ}
    (hmem : diagBase (BaseB.topAt m k) ∈ V) :
    ∃ m' : ℕ, diagBase (BaseB.topAt m' (k + 1)) ∈ V := by
  have hVup : IsUpperSet V := (isOpen_scott_iff.mp hV).1
  have hVinacc := (isOpen_scott_iff.mp hV).2
  let δ : Delta := ⟨m, m + 1, Nat.lt_succ_self m⟩
  let wSeq : ℕ → Word := fun l ↦ Word.ofCons 0 (List.replicate l 0)
  have hmono : StrictMono wSeq := by
    refine strictMono_nat_of_lt_succ fun l ↦ ?_
    rw [Word.lt_iff_length]
    refine ⟨?_, by simp [wSeq]⟩
    change (0 :: List.replicate l 0) <+: (0 :: List.replicate (l + 1) 0)
    rw [List.replicate_succ', ← List.cons_append]
    exact List.prefix_append _ _
  have hDlub := isLUB_diagBase_of_isLUB (range_nonempty _) (isLUB_wordChain m k δ hmono)
  have hDne : (diagBase '' range fun l : ℕ ↦
      (⟨m, k, .elem δ (.word (wSeq l))⟩ : BaseB)).Nonempty :=
    ⟨diagBase ⟨m, k, .elem δ (.word (wSeq 0))⟩, _, ⟨0, rfl⟩, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) (diagBase '' range fun l : ℕ ↦
      (⟨m, k, .elem δ (.word (wSeq l))⟩ : BaseB)) := by
    rintro _ ⟨_, ⟨l₁, rfl⟩, rfl⟩ _ ⟨_, ⟨l₂, rfl⟩, rfl⟩
    refine ⟨diagBase ⟨m, k, .elem δ (.word (wSeq (max l₁ l₂)))⟩,
      ⟨_, ⟨max l₁ l₂, rfl⟩, rfl⟩, ?_, ?_⟩
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, hmono.monotone (le_max_left l₁ l₂)⟩))
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, hmono.monotone (le_max_right l₁ l₂)⟩))
  obtain ⟨_, ⟨_, ⟨l, rfl⟩, rfl⟩, hlV⟩ := hVinacc hDne hDdir hDlub hmem
  refine ⟨f δ (wSeq l), hVup (diagBase_monotone ?_) hlV⟩
  exact (BaseB.rel2_lt (δ := δ) k le_rfl).le

private lemma step_level_add_of_mem_scottOpen {V : Set (DcpoP1 × DcpoP2)}
    (hV : IsOpen[scott (DcpoP1 × DcpoP2) univ] V) {m k : ℕ}
    (hmem : diagBase (BaseB.topAt m k) ∈ V) (d : ℕ) :
    ∃ m' : ℕ, diagBase (BaseB.topAt m' (k + d)) ∈ V := by
  induction d with
  | zero => exact ⟨m, by simpa using hmem⟩
  | succ d ih =>
    obtain ⟨m₁, hm₁⟩ := ih
    obtain ⟨m₂, hm₂⟩ := step_level_of_mem_scottOpen hV hm₁
    exact ⟨m₂, by simpa [Nat.add_assoc] using hm₂⟩

private lemma step_rel4_of_mem_scottOpen {V : Set (DcpoP1 × DcpoP2)}
    (hV : IsOpen[scott (DcpoP1 × DcpoP2) univ] V) (δ : Delta) (k : ℕ) (s : Word)
    (hmem : diagBase (BaseB.topAt (f δ s) k) ∈ V) :
    ∃ c : ℕ, diagBase (BaseB.topAt (f δ (s.snoc c)) k) ∈ V := by
  have hVup : IsUpperSet V := (isOpen_scott_iff.mp hV).1
  have hVinacc := (isOpen_scott_iff.mp hV).2
  have hDlub := isLUB_diagBase_of_isLUB (range_nonempty _) (isLUB_natChain (f δ s) k δ)
  have hDne : (diagBase '' range fun j : ℕ ↦
      (⟨f δ s, k, .elem δ (.nat j)⟩ : BaseB)).Nonempty :=
    ⟨diagBase ⟨f δ s, k, .elem δ (.nat 0)⟩, _, ⟨0, rfl⟩, rfl⟩
  have hDdir : DirectedOn (· ≤ ·) (diagBase '' range fun j : ℕ ↦
      (⟨f δ s, k, .elem δ (.nat j)⟩ : BaseB)) := by
    rintro _ ⟨_, ⟨j₁, rfl⟩, rfl⟩ _ ⟨_, ⟨j₂, rfl⟩, rfl⟩
    refine ⟨diagBase ⟨f δ s, k, .elem δ (.nat (max j₁ j₂))⟩,
      ⟨_, ⟨max j₁ j₂, rfl⟩, rfl⟩, ?_, ?_⟩
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, le_max_left j₁ j₂⟩))
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, le_max_right j₁ j₂⟩))
  obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hcV⟩ := hVinacc hDne hDdir hDlub hmem
  refine ⟨c, hVup (diagBase_monotone ?_) hcV⟩
  exact (BaseB.rel4_lt (δ := δ) k s le_rfl).le

private lemma merge_same_level_of_lt {V₁ V₂ : Set (DcpoP1 × DcpoP2)}
    (hV₁ : IsOpen[scott (DcpoP1 × DcpoP2) univ] V₁)
    (hV₂ : IsOpen[scott (DcpoP1 × DcpoP2) univ] V₂)
    {u₁ u₂ k : ℕ} (hlt : u₁ < u₂)
    (hu₁ : diagBase (BaseB.topAt u₁ k) ∈ V₁)
    (hu₂ : diagBase (BaseB.topAt u₂ k) ∈ V₂) :
    ∃ a : BaseB, a.val = .top ∧ diagBase a ∈ V₁ ∧ diagBase a ∈ V₂ := by
  classical
  have hV₁up : IsUpperSet V₁ := (isOpen_scott_iff.mp hV₁).1
  have hV₁inacc := (isOpen_scott_iff.mp hV₁).2
  have hV₂up : IsUpperSet V₂ := (isOpen_scott_iff.mp hV₂).1
  have hV₂inacc := (isOpen_scott_iff.mp hV₂).2
  let δ : Delta := ⟨u₁, u₂, hlt⟩
  have hD2lub := isLUB_diagBase_of_isLUB (range_nonempty _) (isLUB_natChain u₂ k δ)
  have hD2ne : (diagBase '' range fun j : ℕ ↦
      (⟨u₂, k, .elem δ (.nat j)⟩ : BaseB)).Nonempty :=
    ⟨diagBase ⟨u₂, k, .elem δ (.nat 0)⟩, _, ⟨0, rfl⟩, rfl⟩
  have hD2dir : DirectedOn (· ≤ ·) (diagBase '' range fun j : ℕ ↦
      (⟨u₂, k, .elem δ (.nat j)⟩ : BaseB)) := by
    rintro _ ⟨_, ⟨j₁, rfl⟩, rfl⟩ _ ⟨_, ⟨j₂, rfl⟩, rfl⟩
    refine ⟨diagBase ⟨u₂, k, .elem δ (.nat (max j₁ j₂))⟩,
      ⟨_, ⟨max j₁ j₂, rfl⟩, rfl⟩, ?_, ?_⟩
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, le_max_left j₁ j₂⟩))
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, le_max_right j₁ j₂⟩))
  obtain ⟨_, ⟨_, ⟨r₀, rfl⟩, rfl⟩, hr₀V₂⟩ := hV₂inacc hD2ne hD2dir hD2lub hu₂
  have hs₀V₂ : diagBase (BaseB.topAt (f δ (Word.single r₀)) (k + 1)) ∈ V₂ :=
    hV₂up (diagBase_monotone (BaseB.rel3_lt (δ := δ) k le_rfl).le) hr₀V₂
  let step : {s : Word // diagBase (BaseB.topAt (f δ s) (k + 1)) ∈ V₂} →
      {s : Word // diagBase (BaseB.topAt (f δ s) (k + 1)) ∈ V₂} := fun p ↦
    let h := step_rel4_of_mem_scottOpen hV₂ δ (k + 1) p.1 p.2
    ⟨p.1.snoc (Classical.choose h), Classical.choose_spec h⟩
  let branch : ℕ → {s : Word // diagBase (BaseB.topAt (f δ s) (k + 1)) ∈ V₂} :=
    Nat.rec ⟨Word.single r₀, hs₀V₂⟩ fun _ p ↦ step p
  let wSeq : ℕ → Word := fun n ↦ (branch n).1
  have hmono : StrictMono wSeq := strictMono_nat_of_lt_succ fun n ↦ Word.lt_snoc (branch n).1 _
  have hD1lub := isLUB_diagBase_of_isLUB (range_nonempty _) (isLUB_wordChain u₁ k δ hmono)
  have hD1ne : (diagBase '' range fun n : ℕ ↦
      (⟨u₁, k, .elem δ (.word (wSeq n))⟩ : BaseB)).Nonempty :=
    ⟨diagBase ⟨u₁, k, .elem δ (.word (wSeq 0))⟩, _, ⟨0, rfl⟩, rfl⟩
  have hD1dir : DirectedOn (· ≤ ·) (diagBase '' range fun n : ℕ ↦
      (⟨u₁, k, .elem δ (.word (wSeq n))⟩ : BaseB)) := by
    rintro _ ⟨_, ⟨n₁, rfl⟩, rfl⟩ _ ⟨_, ⟨n₂, rfl⟩, rfl⟩
    refine ⟨diagBase ⟨u₁, k, .elem δ (.word (wSeq (max n₁ n₂)))⟩,
      ⟨_, ⟨max n₁ n₂, rfl⟩, rfl⟩, ?_, ?_⟩
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, hmono.monotone (le_max_left n₁ n₂)⟩))
    · exact diagBase_monotone (BaseB.le_of_val_le ((BaseL.elem_le_elem_iff _ _ _ _).mpr
        ⟨rfl, hmono.monotone (le_max_right n₁ n₂)⟩))
  obtain ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, hnV₁⟩ := hV₁inacc hD1ne hD1dir hD1lub hu₁
  refine ⟨BaseB.topAt (f δ (wSeq n)) (k + 1), rfl, ?_, (branch n).2⟩
  exact hV₁up (diagBase_monotone (BaseB.rel2_lt (δ := δ) k le_rfl).le) hnV₁

private lemma isIrreducible_withScott_diagClosed :
    IsIrreducible (WithScott.toScott '' diagClosed) := by
  refine ⟨⟨WithScott.toScott (diagBase (BaseB.topAt 0 0)),
    ⟨diagBase (BaseB.topAt 0 0), ⟨BaseB.topAt 0 0, rfl, le_rfl, le_rfl⟩, rfl⟩⟩, ?_⟩
  intro U₁ U₂ hU₁ hU₂ hne₁ hne₂
  let V₁ : Set (DcpoP1 × DcpoP2) := WithScott.toScott ⁻¹' U₁
  let V₂ : Set (DcpoP1 × DcpoP2) := WithScott.toScott ⁻¹' U₂
  have hV₁ : IsOpen[scott (DcpoP1 × DcpoP2) univ] V₁ := hU₁
  have hV₂ : IsOpen[scott (DcpoP1 × DcpoP2) univ] V₂ := hU₂
  have hV₁up : IsUpperSet V₁ := (isOpen_scott_iff.mp hV₁).1
  have hV₂up : IsUpperSet V₂ := (isOpen_scott_iff.mp hV₂).1
  obtain ⟨_, ⟨p₁, hp₁diag, rfl⟩, hp₁U₁⟩ := hne₁
  obtain ⟨_, ⟨p₂, hp₂diag, rfl⟩, hp₂U₂⟩ := hne₂
  obtain ⟨a₁, ha₁top, ha₁_1, ha₁_2⟩ := hp₁diag
  obtain ⟨a₂, ha₂top, ha₂_1, ha₂_2⟩ := hp₂diag
  have ha₁V₁ : diagBase (BaseB.topAt a₁.fst a₁.snd) ∈ V₁ := by
    have heq : BaseB.topAt a₁.fst a₁.snd = a₁ := BaseB.ext rfl rfl ha₁top.symm
    rw [heq]
    exact hV₁up ⟨ha₁_1, ha₁_2⟩ hp₁U₁
  have ha₂V₂ : diagBase (BaseB.topAt a₂.fst a₂.snd) ∈ V₂ := by
    have heq : BaseB.topAt a₂.fst a₂.snd = a₂ := BaseB.ext rfl rfl ha₂top.symm
    rw [heq]
    exact hV₂up ⟨ha₂_1, ha₂_2⟩ hp₂U₂
  let k : ℕ := max a₁.snd a₂.snd
  obtain ⟨u₁, hu₁⟩ := step_level_add_of_mem_scottOpen hV₁ ha₁V₁ (k - a₁.snd)
  obtain ⟨u₂, hu₂⟩ := step_level_add_of_mem_scottOpen hV₂ ha₂V₂ (k - a₂.snd)
  rw [Nat.add_sub_of_le (le_max_left a₁.snd a₂.snd)] at hu₁
  rw [Nat.add_sub_of_le (le_max_right a₁.snd a₂.snd)] at hu₂
  have hcommon : ∃ a : BaseB, a.val = .top ∧ diagBase a ∈ V₁ ∧ diagBase a ∈ V₂ := by
    rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
    · exact merge_same_level_of_lt hV₁ hV₂ hlt hu₁ hu₂
    · exact ⟨BaseB.topAt u₁ k, rfl, hu₁, hu₂⟩
    · obtain ⟨a, hatop, haV₂, haV₁⟩ := merge_same_level_of_lt hV₂ hV₁ hgt hu₂ hu₁
      exact ⟨a, hatop, haV₁, haV₂⟩
  obtain ⟨a, hatop, haV₁, haV₂⟩ := hcommon
  exact ⟨WithScott.toScott (diagBase a),
    ⟨diagBase a, ⟨a, hatop, le_rfl, le_rfl⟩, rfl⟩, haV₁, haV₂⟩

/-- **Lemma 4.12** (`arxiv:2609.39246`, line 1320): $\Phi = \downarrow_{P_1 \times P_2}
\{(a, a) \mid a \in \max(B)\}$ is an irreducible closed set in $\Sigma(P_1 \times P_2)$. -/
theorem isIrreducible_diagClosed_and_isClosed :
    IsIrreducible (WithScott.toScott '' diagClosed) ∧
      IsClosed (WithScott.toScott '' diagClosed) :=
  ⟨isIrreducible_withScott_diagClosed, isClosed_withScott_diagClosed⟩

/-! ### 4. Principal Ideal Embedding and Non-Sobriety of $\Sigma(\Gamma P_1 \times \Gamma P_2)$ -/

/-- The principal ideal embedding $\eta : P_1 \times P_2 \to \Gamma P_1 \times \Gamma P_2$,
$(x, y) \mapsto (\downarrow_{P_1} x, \downarrow_{P_2} y)$. -/
@[expose] def principalIdealProd (p : DcpoP1 × DcpoP2) : Gamma DcpoP1 × Gamma DcpoP2 :=
  (Closeds.closure {WithScott.toScott p.1}, Closeds.closure {WithScott.toScott p.2})

/-- Unfolding equation for `principalIdealProd`. -/
theorem principalIdealProd_def (p : DcpoP1 × DcpoP2) :
    principalIdealProd p =
      (Closeds.closure {WithScott.toScott p.1}, Closeds.closure {WithScott.toScott p.2}) :=
  rfl

/-- The Scott-closed relation
$\mathscr{H}_\Phi = \{(U, V) \in \Gamma P_1 \times \Gamma P_2 \mid U \times V \subseteq \Phi\}$
in `WithScott (Gamma DcpoP1 × Gamma DcpoP2)`. -/
@[expose] def diagClosedIdealSet : Set (WithScott (Gamma DcpoP1 × Gamma DcpoP2)) :=
  {FG | (WithScott.toScott ⁻¹' ((WithScott.ofScott FG).1 : Set (WithScott DcpoP1)) : Set DcpoP1) ×ˢ
          (WithScott.toScott ⁻¹' ((WithScott.ofScott FG).2 : Set (WithScott DcpoP2)) : Set DcpoP2) ⊆
        diagClosed}

private lemma mem_closeds_closure_singleton_iff {P : Type*} [Preorder P] {z x : P} :
    WithScott.toScott z ∈ Closeds.closure ({WithScott.toScott x} : Set (WithScott P)) ↔ z ≤ x := by
  change WithScott.toScott z ∈ closure ({WithScott.toScott x} : Set (WithScott P)) ↔ z ≤ x
  rw [IsScott.closure_singleton]
  exact Iff.rfl

private lemma continuous_withScott_principalIdealProd :
    Continuous (fun p : WithScott (DcpoP1 × DcpoP2) ↦
      WithScott.toScott (principalIdealProd (WithScott.ofScott p))) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  intro D hDne hDdir p hp
  let D₀ : Set (DcpoP1 × DcpoP2) := WithScott.ofScott '' D
  let p₀ : DcpoP1 × DcpoP2 := WithScott.ofScott p
  have hp₀ : IsLUB D₀ p₀ :=
    ⟨by rintro _ ⟨q, hq, rfl⟩; exact hp.1 hq, fun b hb ↦ hp.2 fun q hq ↦ hb ⟨q, hq, rfl⟩⟩
  have h1lub : IsLUB (Prod.fst '' D₀) p₀.1 := isLUB_fst_of_isLUB_prod hp₀
  have h2lub : IsLUB (Prod.snd '' D₀) p₀.2 := isLUB_snd_of_isLUB_prod hp₀
  refine ⟨?_, fun B hB ↦ ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    change principalIdealProd (WithScott.ofScott q) ≤ principalIdealProd p₀
    refine ⟨Closeds.closure_le.mpr (singleton_subset_iff.mpr ?_),
      Closeds.closure_le.mpr (singleton_subset_iff.mpr ?_)⟩
    · exact mem_closeds_closure_singleton_iff.mpr (h1lub.1 ⟨WithScott.ofScott q, ⟨q, hq, rfl⟩, rfl⟩)
    · exact mem_closeds_closure_singleton_iff.mpr (h2lub.1 ⟨WithScott.ofScott q, ⟨q, hq, rfl⟩, rfl⟩)
  · change principalIdealProd p₀ ≤ WithScott.ofScott B
    refine ⟨Closeds.closure_le.mpr (singleton_subset_iff.mpr ?_),
      Closeds.closure_le.mpr (singleton_subset_iff.mpr ?_)⟩
    · have hB1 := (isClosed_withScott_iff.mp (WithScott.ofScott B).1.isClosed).2
      refine hB1 ((hDne.image WithScott.ofScott).image Prod.fst)
        (directedOn_fst_of_directedOn_prod (directedOn_image.mpr hDdir)) h1lub ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hle : principalIdealProd (WithScott.ofScott q) ≤ WithScott.ofScott B :=
        hB ⟨q, hq, rfl⟩
      exact hle.1 (subset_closure (mem_singleton _))
    · have hB2 := (isClosed_withScott_iff.mp (WithScott.ofScott B).2.isClosed).2
      refine hB2 ((hDne.image WithScott.ofScott).image Prod.snd)
        (directedOn_snd_of_directedOn_prod (directedOn_image.mpr hDdir)) h2lub ?_
      rintro _ ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      have hle : principalIdealProd (WithScott.ofScott q) ≤ WithScott.ofScott B :=
        hB ⟨q, hq, rfl⟩
      exact hle.2 (subset_closure (mem_singleton _))

private lemma continuous_withScott_prod_mk_left (y : DcpoP2) :
    Continuous (fun x : WithScott DcpoP1 ↦
      WithScott.toScott ((WithScott.ofScott x, y) : DcpoP1 × DcpoP2)) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  intro D hDne _ u hu
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact ⟨hu.1 hx, le_rfl⟩, fun b hb ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := hDne
  exact ⟨hu.2 fun x hx ↦ (hb ⟨x, hx, rfl⟩).1, (hb ⟨x₀, hx₀, rfl⟩).2⟩

private lemma continuous_withScott_prod_mk_right (x : DcpoP1) :
    Continuous (fun y : WithScott DcpoP2 ↦
      WithScott.toScott ((x, WithScott.ofScott y) : DcpoP1 × DcpoP2)) := by
  rw [← IsScott.scottContinuousOn_iff_continuous (D := univ) (fun _ _ _ ↦ trivial),
    scottContinuousOn_univ]
  intro D hDne _ u hu
  refine ⟨by rintro _ ⟨y, hy, rfl⟩; exact ⟨le_rfl, hu.1 hy⟩, fun b hb ↦ ?_⟩
  obtain ⟨y₀, hy₀⟩ := hDne
  exact ⟨(hb ⟨y₀, hy₀, rfl⟩).1, hu.2 fun y hy ↦ (hb ⟨y, hy, rfl⟩).2⟩

private lemma isClosed_diagClosedIdealSet : IsClosed diagClosedIdealSet := by
  rw [isClosed_withScott_iff]
  refine ⟨?_, ?_⟩
  · rintro FG₂ FG₁ hle hFG₂ ⟨x, y⟩ ⟨hx, hy⟩
    exact hFG₂ ⟨hle.1 hx, hle.2 hy⟩
  · intro 𝒟 h𝒟ne h𝒟dir FG hLUB h𝒟sub
    have hFG_eq : FG = sSup 𝒟 := hLUB.unique (isLUB_sSup 𝒟)
    subst hFG_eq
    have hsup_le : (sSup 𝒟 : Gamma DcpoP1 × Gamma DcpoP2) ≤
        (sSup (Prod.fst '' 𝒟), sSup (Prod.snd '' 𝒟)) :=
      sSup_le fun H hH ↦ ⟨le_sSup (mem_image_of_mem Prod.fst hH),
        le_sSup (mem_image_of_mem Prod.snd hH)⟩
    have h1_eq : (sSup 𝒟 : Gamma DcpoP1 × Gamma DcpoP2).1 = sSup (Prod.fst '' 𝒟) :=
      le_antisymm hsup_le.1 (sSup_le (by rintro _ ⟨H, hH, rfl⟩; exact (le_sSup hH).1))
    have h2_eq : (sSup 𝒟 : Gamma DcpoP1 × Gamma DcpoP2).2 = sSup (Prod.snd '' 𝒟) :=
      le_antisymm hsup_le.2 (sSup_le (by rintro _ ⟨H, hH, rfl⟩; exact (le_sSup hH).2))
    let S_set : Set (WithScott DcpoP1) := ⋃ F ∈ Prod.fst '' 𝒟, (F : Set (WithScott DcpoP1))
    let T_set : Set (WithScott DcpoP2) := ⋃ G ∈ Prod.snd '' 𝒟, (G : Set (WithScott DcpoP2))
    have hST_sub : ∀ x y, WithScott.toScott x ∈ S_set → WithScott.toScott y ∈ T_set →
        (x, y) ∈ diagClosed := by
      intro x y hxS hyT
      obtain ⟨_, ⟨H₁, hH₁, rfl⟩, hxH₁⟩ := mem_iUnion₂.mp hxS
      obtain ⟨_, ⟨H₂, hH₂, rfl⟩, hyH₂⟩ := mem_iUnion₂.mp hyT
      obtain ⟨H₃, hH₃, hle₁, hle₂⟩ := h𝒟dir H₁ hH₁ H₂ hH₂
      exact h𝒟sub hH₃ ⟨hle₁.1 hxH₁, hle₂.2 hyH₂⟩
    have hScl_T : ∀ y, WithScott.toScott y ∈ T_set →
        ∀ x, WithScott.toScott x ∈
            ((sSup 𝒟 : Gamma DcpoP1 × Gamma DcpoP2).1 : Set (WithScott DcpoP1)) →
          (x, y) ∈ diagClosed := by
      intro y hyT x hxSup
      have hKcl : IsClosed ((fun z : WithScott DcpoP1 ↦
          WithScott.toScott ((WithScott.ofScott z, y) : DcpoP1 × DcpoP2)) ⁻¹'
          (WithScott.toScott '' diagClosed)) :=
        isClosed_withScott_diagClosed.preimage (continuous_withScott_prod_mk_left y)
      have hSsub : S_set ⊆ (fun z : WithScott DcpoP1 ↦
          WithScott.toScott ((WithScott.ofScott z, y) : DcpoP1 × DcpoP2)) ⁻¹'
          (WithScott.toScott '' diagClosed) := by
        intro z hzS
        exact ⟨(WithScott.ofScott z, y), hST_sub (WithScott.ofScott z) y hzS hyT, rfl⟩
      rw [h1_eq, Closeds.coe_sSup, sUnion_image] at hxSup
      have hmem := closure_minimal hSsub hKcl hxSup
      obtain ⟨p, hpdiag, hpeq⟩ := hmem
      have hp' : p = (x, y) := WithScott.toScott.injective hpeq
      exact hp' ▸ hpdiag
    rintro ⟨x, y⟩ ⟨hxSup, hySup⟩
    dsimp only [mem_preimage, WithScott.ofScott_toScott] at hxSup hySup
    have hLcl : IsClosed ((fun z : WithScott DcpoP2 ↦
        WithScott.toScott ((x, WithScott.ofScott z) : DcpoP1 × DcpoP2)) ⁻¹'
        (WithScott.toScott '' diagClosed)) :=
      isClosed_withScott_diagClosed.preimage (continuous_withScott_prod_mk_right x)
    have hTsub : T_set ⊆ (fun z : WithScott DcpoP2 ↦
        WithScott.toScott ((x, WithScott.ofScott z) : DcpoP1 × DcpoP2)) ⁻¹'
        (WithScott.toScott '' diagClosed) := by
      intro z hzT
      exact ⟨(x, WithScott.ofScott z), hScl_T (WithScott.ofScott z) hzT x hxSup, rfl⟩
    rw [h2_eq, Closeds.coe_sSup, sUnion_image] at hySup
    have hmem := closure_minimal hTsub hLcl hySup
    obtain ⟨p, hpdiag, hpeq⟩ := hmem
    have hp' : p = (x, y) := WithScott.toScott.injective hpeq
    exact hp' ▸ hpdiag

private lemma closure_principalIdealProd_diagClosed_subset :
    closure ((fun p : WithScott (DcpoP1 × DcpoP2) ↦
      WithScott.toScott (principalIdealProd (WithScott.ofScott p))) ''
      (WithScott.toScott '' diagClosed)) ⊆ diagClosedIdealSet := by
  refine closure_minimal ?_ isClosed_diagClosedIdealSet
  rintro _ ⟨_, ⟨p, hpdiag, rfl⟩, rfl⟩ ⟨x, y⟩ ⟨hx, hy⟩
  have hxp : x ≤ p.1 := mem_closeds_closure_singleton_iff.mp hx
  have hyp : y ≤ p.2 := mem_closeds_closure_singleton_iff.mp hy
  exact isLowerSet_diagClosed (show (x, y) ≤ p from ⟨hxp, hyp⟩) hpdiag

/-- **Theorem 4.13** (`arxiv:2609.39246`, line 1325): Let $P_1$ and $P_2$ be the dcpos of
Section 3. Then $\Sigma(\Gamma P_1 \times \Gamma P_2)$ is not sober. -/
theorem not_quasiSober_withScott_prod_gamma :
    ¬ QuasiSober (WithScott (Gamma DcpoP1 × Gamma DcpoP2)) := by
  intro hQS
  let etaScott : WithScott (DcpoP1 × DcpoP2) → WithScott (Gamma DcpoP1 × Gamma DcpoP2) :=
    fun p ↦ WithScott.toScott (principalIdealProd (WithScott.ofScott p))
  let 𝒞 : Set (WithScott (Gamma DcpoP1 × Gamma DcpoP2)) :=
    closure (etaScott '' (WithScott.toScott '' diagClosed))
  have h𝒞irr : IsIrreducible 𝒞 :=
    (isIrreducible_withScott_diagClosed.image etaScott
      continuous_withScott_principalIdealProd.continuousOn).closure
  obtain ⟨FG, hFGmem, hFGtop⟩ :=
    (quasiSober_withScott_iff_forall_isGreatest.mp hQS) 𝒞 h𝒞irr isClosed_closure
  let u : BaseB := BaseB.topAt 0 0
  let v : BaseB := BaseB.topAt 1 0
  have hu_mem : etaScott (WithScott.toScott (diagBase u)) ∈ 𝒞 :=
    subset_closure ⟨WithScott.toScott (diagBase u),
      ⟨diagBase u, ⟨u, rfl, le_rfl, le_rfl⟩, rfl⟩, rfl⟩
  have hv_mem : etaScott (WithScott.toScott (diagBase v)) ∈ 𝒞 :=
    subset_closure ⟨WithScott.toScott (diagBase v),
      ⟨diagBase v, ⟨v, rfl, le_rfl, le_rfl⟩, rfl⟩, rfl⟩
  have hule : principalIdealProd (diagBase u) ≤ WithScott.ofScott FG := hFGtop hu_mem
  have hvle : principalIdealProd (diagBase v) ≤ WithScott.ofScott FG := hFGtop hv_mem
  have huFG : WithScott.toScott (DcpoP1.base u) ∈
      ((WithScott.ofScott FG).1 : Set (WithScott DcpoP1)) :=
    hule.1 (subset_closure (mem_singleton _))
  have hvFG : WithScott.toScott (DcpoP2.base v) ∈
      ((WithScott.ofScott FG).2 : Set (WithScott DcpoP2)) :=
    hvle.2 (subset_closure (mem_singleton _))
  have huv_diag : (DcpoP1.base u, DcpoP2.base v) ∈ diagClosed :=
    closure_principalIdealProd_diagClosed_subset hFGmem ⟨huFG, hvFG⟩
  obtain ⟨a, hatop, hua, hva⟩ := huv_diag
  have hua' : u ≤ a := (DcpoP1.base_le_base_iff u a).mp hua
  have hva' : v ≤ a := (DcpoP2.base_le_base_iff v a).mp hva
  have hau : a = u := (maxB_iff u).mp rfl a hua'
  have hav : a = v := (maxB_iff v).mp rfl a hva'
  have huv : u = v := hau.symm.trans hav
  exact absurd (BaseB.topAt_inj.mp huv).1 (by decide)

end Papers.arxiv_2609_39246
