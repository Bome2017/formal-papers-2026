module

public import Papers.arxiv_2607_05828.CoherentCounterexample
public import PaperLib.Topology.Order.ScottLawson

/-!
# Directed-Complete Poset $P = M \cup A \cup B$ and its Maximal Subspace

Formalization of the poset construction, directed completeness, and maximal-point homeomorphism
$M \simeq_t X$ in Section 5 (Example 5.1) of Rongqi Xiao and
Xiaodong Jia, "Coherence of Smyth powerspaces" (`arXiv:2607.05828`, 2026-07-07).

## Main declarations

- `Papers.arxiv_2607_05828.ScottCounterexample`: the countable poset
  $P = M \cup A \cup B$ with $M = \{p_n : n \in \mathbb{N}\} \cup \{q_n : n \in \mathbb{N}\}$,
  $A = \{a_{i,k} : i, k \in \mathbb{N}\}$, and $B = \{b_{i,k} : i, k \in \mathbb{N}\}$.
- `Papers.arxiv_2607_05828.scottLe`: explicit order relation on $P$.
- `Papers.arxiv_2607_05828.scottCounterexample_isDirectedComplete`: $P$ is a dcpo
  (`Order.IsDirectedComplete ScottCounterexample`).
- `Papers.arxiv_2607_05828.scottMaximalSet`: the subspace $M = M^+ \cup M^-$ of maximal points
  in $\Sigma P$.
- `Papers.arxiv_2607_05828.scottMaximalHomeomorph`: the homeomorphism $X \simeq_t M$ from the
  Section 4 space $X$ to the maximal subspace $M \subseteq \Sigma P$.

## Source correspondence

- `main.tex` (`arXiv:2607.05828`, Section 5, lines 572–768):
  Example 5.1 (`\label{ex:scott-counterexample}`, dcpo proof and homeomorphism $M \simeq_t X$).

## Formalization Notes

None.
-/

public section

open Set Filter Topology TopologicalSpace

namespace Papers.arxiv_2607_05828

/-! ### The poset $P = M \cup A \cup B$ and directed completeness -/

/-- Underlying set $P = M^+ \cup M^- \cup A \cup B$ of Example 5.1, where $p_n, q_n$
($n \in \mathbb{N}$) are the maximal points and $a_{i,k}, b_{i,k}$ ($i, k \in \mathbb{N}$) form
the ascending chains. -/
inductive ScottCounterexample : Type
  | p : ℕ → ScottCounterexample
  | q : ℕ → ScottCounterexample
  | a : ℕ → ℕ → ScottCounterexample
  | b : ℕ → ℕ → ScottCounterexample
  deriving DecidableEq

/-- Reflexive-transitive closure of the generating order relations on $P$:
$a_{i,k} \le a_{i,\ell} \le p_i$ ($k \le \ell$),
$b_{i,k} \le b_{i,\ell} \le q_i$ ($k \le \ell$),
$a_{i,k} \le p_m$ ($m \ge k$), and
$b_{i,k} \le p_m, q_m$ ($m \ge k$). -/
@[expose]
def scottLe : ScottCounterexample → ScottCounterexample → Prop
  | .p n, .p m => n = m
  | .q n, .q m => n = m
  | .a i k, .a j ℓ => i = j ∧ k ≤ ℓ
  | .a i k, .p m => m = i ∨ k ≤ m
  | .b i k, .b j ℓ => i = j ∧ k ≤ ℓ
  | .b _ k, .p m => k ≤ m
  | .b i k, .q m => m = i ∨ k ≤ m
  | _, _ => False

@[simp] theorem scottLe_p_p (n m : ℕ) : scottLe (.p n) (.p m) ↔ n = m := Iff.rfl
@[simp] theorem scottLe_q_q (n m : ℕ) : scottLe (.q n) (.q m) ↔ n = m := Iff.rfl
@[simp] theorem scottLe_a_a (i k j ℓ : ℕ) : scottLe (.a i k) (.a j ℓ) ↔ i = j ∧ k ≤ ℓ := Iff.rfl
@[simp] theorem scottLe_a_p (i k m : ℕ) : scottLe (.a i k) (.p m) ↔ m = i ∨ k ≤ m := Iff.rfl
@[simp] theorem scottLe_b_b (i k j ℓ : ℕ) : scottLe (.b i k) (.b j ℓ) ↔ i = j ∧ k ≤ ℓ := Iff.rfl
@[simp] theorem scottLe_b_p (i k m : ℕ) : scottLe (.b i k) (.p m) ↔ k ≤ m := Iff.rfl
@[simp] theorem scottLe_b_q (i k m : ℕ) : scottLe (.b i k) (.q m) ↔ m = i ∨ k ≤ m := Iff.rfl

instance : PartialOrder ScottCounterexample where
  le := scottLe
  le_refl x := by cases x <;> simp [scottLe]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [scottLe] at hxy hyz ⊢
    · exact hxy.trans hyz
    · exact hxy.trans hyz
    · subst hyz; exact hxy
    · rcases hyz with rfl | hle
      · exact Or.inl hxy.1.symm
      · exact Or.inr (hxy.2.trans hle)
    · exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
    · subst hyz; exact hxy
    · subst hyz; exact hxy
    · exact hxy.2.trans hyz
    · rcases hyz with rfl | hle
      · exact Or.inl hxy.1.symm
      · exact Or.inr (hxy.2.trans hle)
    · exact ⟨hxy.1.trans hyz.1, hxy.2.trans hyz.2⟩
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [scottLe] at hxy hyx ⊢
    · subst hxy; rfl
    · subst hxy; rfl
    · obtain ⟨rfl, h1⟩ := hxy
      obtain ⟨_, h2⟩ := hyx
      obtain rfl := le_antisymm h1 h2
      rfl
    · obtain ⟨rfl, h1⟩ := hxy
      obtain ⟨_, h2⟩ := hyx
      obtain rfl := le_antisymm h1 h2
      rfl

/-- Example 5.1 (part 1): $P$ is a directed-complete poset (dcpo). -/
theorem scottCounterexample_isDirectedComplete :
    Order.IsDirectedComplete ScottCounterexample where
  exists_isLUB := by
    intro D hD_ne hD_dir
    by_cases hmax : ∃ x ∈ D, (∃ n, x = .p n) ∨ (∃ n, x = .q n)
    · obtain ⟨x₀, hx₀D, ⟨n, rfl⟩ | ⟨n, rfl⟩⟩ := hmax
      · refine ⟨.p n, ⟨fun y hyD ↦ ?_, fun u hu ↦ hu hx₀D⟩⟩
        obtain ⟨z, hzD, hxz, hyz⟩ := hD_dir (.p n) hx₀D y hyD
        cases z <;> simp only [LE.le, scottLe] at hxz
        subst hxz
        exact hyz
      · refine ⟨.q n, ⟨fun y hyD ↦ ?_, fun u hu ↦ hu hx₀D⟩⟩
        obtain ⟨z, hzD, hxz, hyz⟩ := hD_dir (.q n) hx₀D y hyD
        cases z <;> simp only [LE.le, scottLe] at hxz
        subst hxz
        exact hyz
    · push Not at hmax
      obtain ⟨d₀, hd₀D⟩ := hD_ne
      cases d₀ with
      | p n => exact ((hmax (.p n) hd₀D).1 n rfl).elim
      | q n => exact ((hmax (.q n) hd₀D).2 n rfl).elim
      | a i k₀ =>
        have hD_form : ∀ y ∈ D, ∃ r : ℕ, y = .a i r := by
          intro y hyD
          obtain ⟨z, hzD, hxz, hyz⟩ := hD_dir (.a i k₀) hd₀D y hyD
          cases z with
          | p m => exact ((hmax (.p m) hzD).1 m rfl).elim
          | q m => exact ((hmax (.q m) hzD).2 m rfl).elim
          | b j ℓ => cases hxz
          | a j ℓ =>
            simp only [LE.le, scottLe] at hxz
            obtain ⟨rfl, _⟩ := hxz
            cases y with
            | p m => exact ((hmax (.p m) hyD).1 m rfl).elim
            | q m => exact ((hmax (.q m) hyD).2 m rfl).elim
            | b j' r => cases hyz
            | a j' r =>
              simp only [LE.le, scottLe] at hyz
              exact ⟨r, by rw [hyz.1]⟩
        let K : Set ℕ := {r | .a i r ∈ D}
        have hK_ne : K.Nonempty := ⟨k₀, hd₀D⟩
        by_cases hK_bdd : BddAbove K
        · let rₘ : ℕ := sSup K
          have hrₘ_mem : .a i rₘ ∈ D := Nat.sSup_mem hK_ne hK_bdd
          refine ⟨.a i rₘ, ⟨fun y hyD ↦ ?_, fun u hu ↦ hu hrₘ_mem⟩⟩
          obtain ⟨r, rfl⟩ := hD_form y hyD
          exact ⟨rfl, le_csSup hK_bdd hyD⟩
        · refine ⟨.p i, ⟨fun y hyD ↦ ?_, fun u hu ↦ ?_⟩⟩
          · obtain ⟨r, rfl⟩ := hD_form y hyD
            exact Or.inl rfl
          · have hu_le : .a i k₀ ≤ u := hu hd₀D
            cases u with
            | p m =>
              by_cases hmi : m = i
              · subst hmi; exact le_rfl
              · have hex : ∃ r ∈ K, m + 1 ≤ r := by
                  by_contra hall
                  push Not at hall
                  exact hK_bdd ⟨m, fun r hr ↦ Nat.lt_succ_iff.mp (hall r hr)⟩
                obtain ⟨r, hrD, hmr⟩ := hex
                have hle_u : ScottCounterexample.a i r ≤ .p m := hu hrD
                change scottLe (.a i r) (.p m) at hle_u
                simp only [scottLe] at hle_u
                rcases hle_u with rfl | hrm
                · exact (hmi rfl).elim
                · omega
            | q m => cases hu_le
            | b j ℓ => cases hu_le
            | a j ℓ =>
              have hex : ∃ r ∈ K, ℓ + 1 ≤ r := by
                by_contra hall
                push Not at hall
                exact hK_bdd ⟨ℓ, fun r hr ↦ Nat.lt_succ_iff.mp (hall r hr)⟩
              obtain ⟨r, hrD, hℓr⟩ := hex
              have hle_u : ScottCounterexample.a i r ≤ .a j ℓ := hu hrD
              change scottLe (.a i r) (.a j ℓ) at hle_u
              simp only [scottLe] at hle_u
              omega
      | b i k₀ =>
        have hD_form : ∀ y ∈ D, ∃ r : ℕ, y = .b i r := by
          intro y hyD
          obtain ⟨z, hzD, hxz, hyz⟩ := hD_dir (.b i k₀) hd₀D y hyD
          cases z with
          | p m => exact ((hmax (.p m) hzD).1 m rfl).elim
          | q m => exact ((hmax (.q m) hzD).2 m rfl).elim
          | a j ℓ => cases hxz
          | b j ℓ =>
            change scottLe (.b i k₀) (.b j ℓ) at hxz
            simp only [scottLe] at hxz
            obtain ⟨rfl, _⟩ := hxz
            cases y with
            | p m => exact ((hmax (.p m) hyD).1 m rfl).elim
            | q m => exact ((hmax (.q m) hyD).2 m rfl).elim
            | a j' r => cases hyz
            | b j' r =>
              change scottLe (.b j' r) (.b i ℓ) at hyz
              simp only [scottLe] at hyz
              exact ⟨r, by rw [hyz.1]⟩
        let K : Set ℕ := {r | .b i r ∈ D}
        have hK_ne : K.Nonempty := ⟨k₀, hd₀D⟩
        by_cases hK_bdd : BddAbove K
        · let rₘ : ℕ := sSup K
          have hrₘ_mem : .b i rₘ ∈ D := Nat.sSup_mem hK_ne hK_bdd
          refine ⟨.b i rₘ, ⟨fun y hyD ↦ ?_, fun u hu ↦ hu hrₘ_mem⟩⟩
          obtain ⟨r, rfl⟩ := hD_form y hyD
          exact ⟨rfl, le_csSup hK_bdd hyD⟩
        · refine ⟨.q i, ⟨fun y hyD ↦ ?_, fun u hu ↦ ?_⟩⟩
          · obtain ⟨r, rfl⟩ := hD_form y hyD
            exact Or.inl rfl
          · have hu_le : .b i k₀ ≤ u := hu hd₀D
            cases u with
            | q m =>
              by_cases hmi : m = i
              · subst hmi; exact le_rfl
              · have hex : ∃ r ∈ K, m + 1 ≤ r := by
                  by_contra hall
                  push Not at hall
                  exact hK_bdd ⟨m, fun r hr ↦ Nat.lt_succ_iff.mp (hall r hr)⟩
                obtain ⟨r, hrD, hmr⟩ := hex
                have hle_u : ScottCounterexample.b i r ≤ .q m := hu hrD
                change scottLe (.b i r) (.q m) at hle_u
                simp only [scottLe] at hle_u
                rcases hle_u with rfl | hrm
                · exact (hmi rfl).elim
                · omega
            | p m =>
              have hex : ∃ r ∈ K, m + 1 ≤ r := by
                by_contra hall
                push Not at hall
                exact hK_bdd ⟨m, fun r hr ↦ Nat.lt_succ_iff.mp (hall r hr)⟩
              obtain ⟨r, hrD, hmr⟩ := hex
              have hle_u : ScottCounterexample.b i r ≤ .p m := hu hrD
              change scottLe (.b i r) (.p m) at hle_u
              simp only [scottLe] at hle_u
              omega
            | a j ℓ => cases hu_le
            | b j ℓ =>
              have hex : ∃ r ∈ K, ℓ + 1 ≤ r := by
                by_contra hall
                push Not at hall
                exact hK_bdd ⟨ℓ, fun r hr ↦ Nat.lt_succ_iff.mp (hall r hr)⟩
              obtain ⟨r, hrD, hℓr⟩ := hex
              have hle_u : ScottCounterexample.b i r ≤ .b j ℓ := hu hrD
              change scottLe (.b i r) (.b j ℓ) at hle_u
              simp only [scottLe] at hle_u
              omega

/-! ### Homeomorphism between maximal points $M \subseteq \Sigma P$ and the Section 4 space $X$ -/

/-- The subset $M = M^+ \cup M^-$ of maximal points in $\Sigma P$. -/
@[expose]
def scottMaximalSet : Set (WithScott ScottCounterexample) :=
  {x | (∃ n, x = WithScott.toScott (.p n)) ∨ (∃ n, x = WithScott.toScott (.q n))}

theorem scottMaximal_le_iff {m x : WithScott ScottCounterexample} (hm : m ∈ scottMaximalSet) :
    m ≤ x ↔ x = m := by
  rcases hm with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · cases x with
    | h y =>
      change scottLe (.p n) y ↔ WithScott.toScott y = WithScott.toScott (.p n)
      cases y <;> simp [scottLe, WithScott.toScott.injective.eq_iff, eq_comm]
  · cases x with
    | h y =>
      change scottLe (.q n) y ↔ WithScott.toScott y = WithScott.toScott (.q n)
      cases y <;> simp [scottLe, WithScott.toScott.injective.eq_iff, eq_comm]

theorem isOpen_compl_lowerClosure_of_finite {α : Type*} [Preorder α]
    {F : Set (WithScott α)} (hF : F.Finite) :
    IsOpen ((lowerClosure F : Set (WithScott α))ᶜ) := by
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
  refine ⟨(lowerClosure F).lower.compl, ?_⟩
  intro D _ hD_ne hD_dir s hs_lub hs_mem
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hD_sub : D ⊆ ⋃ f ∈ F, Iic f := by
    intro d hdD
    have hd_lc : d ∈ (lowerClosure F : Set (WithScott α)) := by
      by_contra hd_not
      have hne : (D ∩ (lowerClosure F : Set (WithScott α))ᶜ).Nonempty := ⟨d, hdD, hd_not⟩
      rw [hdisj] at hne
      exact Set.not_nonempty_empty hne
    obtain ⟨f, hfF, hdf⟩ := mem_lowerClosure.mp hd_lc
    exact mem_iUnion₂.mpr ⟨f, hfF, hdf⟩
  have hex_f : ∃ f ∈ F, D ⊆ Iic f := by
    by_contra hno
    push Not at hno
    simp only [Set.not_subset] at hno
    choose g hgD hg_not using hno
    have hF_ne : F.Nonempty := by
      obtain ⟨d₀, hd₀D⟩ := hD_ne
      obtain ⟨f₀, hf₀F, _⟩ := mem_iUnion₂.mp (hD_sub hd₀D)
      exact ⟨f₀, hf₀F⟩
    classical
    let G : Finset (WithScott α) :=
      hF.toFinset.attach.image fun f ↦ g f.1 (hF.mem_toFinset.mp f.2)
    have hG_ne : G.Nonempty := by
      obtain ⟨f₀, hf₀F⟩ := hF_ne
      exact ⟨g f₀ hf₀F, Finset.mem_image.mpr
        ⟨⟨f₀, hF.mem_toFinset.mpr hf₀F⟩, Finset.mem_attach _ _, rfl⟩⟩
    have hG_sub : (G : Set (WithScott α)) ⊆ D := by
      intro x hxG
      simp only [G, Finset.coe_image, Finset.coe_attach, mem_image, Subtype.exists,
        Finite.mem_toFinset] at hxG
      obtain ⟨f, hfF, _, rfl⟩ := hxG
      exact hgD f hfF
    have hex_ub : ∀ s : Finset (WithScott α),
        s.Nonempty → (s : Set (WithScott α)) ⊆ D → ∃ z ∈ D, ∀ x ∈ s, x ≤ z := by
      intro s
      induction s using Finset.induction_on with
      | empty => rintro ⟨_, h⟩; exact (Finset.notMem_empty _ h).elim
      | insert a s ha ih =>
        intro _ hasD
        have haD : a ∈ D := hasD (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        by_cases hs_ne : s.Nonempty
        · obtain ⟨z₀, hz₀D, hz₀_ub⟩ := ih hs_ne fun x hx ↦
            hasD (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
          obtain ⟨z, hzD, haz, hz₀z⟩ := hD_dir a haD z₀ hz₀D
          refine ⟨z, hzD, fun x hx ↦ ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hxs
          · exact haz
          · exact (hz₀_ub x hxs).trans hz₀z
        · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne
          subst hs_ne
          exact ⟨a, haD, fun x hx ↦ by rw [Finset.mem_singleton.mp hx]⟩
    obtain ⟨z, hzD, hz_ub⟩ := hex_ub G hG_ne hG_sub
    obtain ⟨f, hfF, hzf⟩ := mem_iUnion₂.mp (hD_sub hzD)
    have hgf_mem : g f hfF ∈ G :=
      Finset.mem_image.mpr ⟨⟨f, hF.mem_toFinset.mpr hfF⟩, Finset.mem_attach _ _, rfl⟩
    exact hg_not f hfF ((hz_ub (g f hfF) hgf_mem).trans hzf)
  obtain ⟨f, hfF, hDf⟩ := hex_f
  exact hs_mem (mem_lowerClosure.mpr ⟨f, hfF, hs_lub.2 hDf⟩)

theorem exists_a_ge_mem_of_isLUB_p {n N : ℕ} {D : Set (WithScott ScottCounterexample)}
    (hs_lub : IsLUB D (WithScott.toScott (.p n))) (hpnD : WithScott.toScott (.p n) ∉ D) :
    ∃ k ≥ N, WithScott.toScott (.a n k) ∈ D := by
  by_contra hno
  push Not at hno
  have hub : WithScott.toScott (.p (n + N + 1)) ∈ upperBounds D := by
    intro d hdD
    have hle : d ≤ WithScott.toScott (.p n) := hs_lub.1 hdD
    cases d with
    | h y =>
      cases y with
      | p m =>
        change scottLe (.p m) (.p n) at hle
        simp only [scottLe] at hle
        subst hle
        exact (hpnD hdD).elim
      | q m => cases hle
      | a i k =>
        change scottLe (.a i k) (.p n) at hle
        change scottLe (.a i k) (.p (n + N + 1))
        simp only [scottLe] at hle ⊢
        rcases hle with rfl | hkn
        · have hkN : k < N := by
            by_contra hge
            exact hno k (Nat.not_lt.mp hge) hdD
          exact Or.inr (by omega)
        · exact Or.inr (by omega)
      | b i k =>
        change scottLe (.b i k) (.p n) at hle
        change scottLe (.b i k) (.p (n + N + 1))
        simp only [scottLe] at hle ⊢
        omega
  have hle := hs_lub.2 hub
  change scottLe (.p n) (.p (n + N + 1)) at hle
  simp only [scottLe] at hle
  omega

theorem exists_b_mem_of_isLUB_q {n : ℕ} {D : Set (WithScott ScottCounterexample)}
    (hs_lub : IsLUB D (WithScott.toScott (.q n))) (hqnD : WithScott.toScott (.q n) ∉ D) :
    ∃ k : ℕ, WithScott.toScott (.b n k) ∈ D := by
  by_contra hno
  push Not at hno
  have hub : WithScott.toScott (.q (n + 1)) ∈ upperBounds D := by
    intro d hdD
    have hle : d ≤ WithScott.toScott (.q n) := hs_lub.1 hdD
    cases d with
    | h y =>
      cases y with
      | q m =>
        change scottLe (.q m) (.q n) at hle
        simp only [scottLe] at hle
        subst hle
        exact (hqnD hdD).elim
      | p m => cases hle
      | a i k => cases hle
      | b i k =>
        change scottLe (.b i k) (.q n) at hle
        change scottLe (.b i k) (.q (n + 1))
        simp only [scottLe] at hle ⊢
        rcases hle with rfl | hkn
        · exact (hno k hdD).elim
        · exact Or.inr (by omega)
  have hle := hs_lub.2 hub
  change scottLe (.q n) (.q (n + 1)) at hle
  simp only [scottLe] at hle
  omega

theorem mem_of_isLUB_a {i k : ℕ} {D : Set (WithScott ScottCounterexample)}
    (hD_ne : D.Nonempty) (hs_lub : IsLUB D (WithScott.toScott (.a i k))) :
    WithScott.toScott (.a i k) ∈ D := by
  by_contra hnotD
  have hD_below : ∀ d ∈ D, ∃ ℓ < k, d = WithScott.toScott (.a i ℓ) := by
    intro d hdD
    have hle : d ≤ WithScott.toScott (.a i k) := hs_lub.1 hdD
    cases d with
    | h d =>
      cases d with
      | p m => cases hle
      | q m => cases hle
      | b j ℓ => cases hle
      | a j ℓ =>
        change scottLe (.a j ℓ) (.a i k) at hle
        simp only [scottLe] at hle
        obtain ⟨rfl, hℓk⟩ := hle
        refine ⟨ℓ, ?_, rfl⟩
        rcases Nat.lt_or_eq_of_le hℓk with hlt | rfl
        · exact hlt
        · exact (hnotD hdD).elim
  cases k with
  | zero =>
    obtain ⟨d₀, hd₀D⟩ := hD_ne
    obtain ⟨ℓ, hlt, _⟩ := hD_below d₀ hd₀D
    omega
  | succ k' =>
    have hub : WithScott.toScott (.a i k') ∈ upperBounds D := by
      intro d hdD
      obtain ⟨ℓ, hlt, rfl⟩ := hD_below d hdD
      exact ⟨rfl, Nat.lt_succ_iff.mp hlt⟩
    have hle := hs_lub.2 hub
    change scottLe (.a i (k' + 1)) (.a i k') at hle
    simp only [scottLe] at hle
    omega

theorem mem_of_isLUB_b {i k : ℕ} {D : Set (WithScott ScottCounterexample)}
    (hD_ne : D.Nonempty) (hs_lub : IsLUB D (WithScott.toScott (.b i k))) :
    WithScott.toScott (.b i k) ∈ D := by
  by_contra hnotD
  have hD_below : ∀ d ∈ D, ∃ ℓ < k, d = WithScott.toScott (.b i ℓ) := by
    intro d hdD
    have hle : d ≤ WithScott.toScott (.b i k) := hs_lub.1 hdD
    cases d with
    | h d =>
      cases d with
      | p m => cases hle
      | q m => cases hle
      | a j ℓ => cases hle
      | b j ℓ =>
        change scottLe (.b j ℓ) (.b i k) at hle
        simp only [scottLe] at hle
        obtain ⟨rfl, hℓk⟩ := hle
        refine ⟨ℓ, ?_, rfl⟩
        rcases Nat.lt_or_eq_of_le hℓk with hlt | rfl
        · exact hlt
        · exact (hnotD hdD).elim
  cases k with
  | zero =>
    obtain ⟨d₀, hd₀D⟩ := hD_ne
    obtain ⟨ℓ, hlt, _⟩ := hD_below d₀ hd₀D
    omega
  | succ k' =>
    have hub : WithScott.toScott (.b i k') ∈ upperBounds D := by
      intro d hdD
      obtain ⟨ℓ, hlt, rfl⟩ := hD_below d hdD
      exact ⟨rfl, Nat.lt_succ_iff.mp hlt⟩
    have hle := hs_lub.2 hub
    change scottLe (.b i (k' + 1)) (.b i k') at hle
    simp only [scottLe] at hle
    omega

/-- Example 5.1 (part 2): the subspace $M \subseteq \Sigma P$ of maximal points is homeomorphic
to the Section 4 space $X$ via $\eta(n^+) = p_n$, $\eta(n^-) = q_n$. -/
@[expose]
def scottMaximalHomeomorph : CoherentCounterexample ≃ₜ scottMaximalSet where
  toFun := fun
    | .pos n => ⟨WithScott.toScott (.p n), Or.inl ⟨n, rfl⟩⟩
    | .neg n => ⟨WithScott.toScott (.q n), Or.inr ⟨n, rfl⟩⟩
  invFun x :=
    match WithScott.ofScott x.1 with
    | .p n => .pos n
    | .q n => .neg n
    | .a _ _ => .pos 0
    | .b _ _ => .pos 0
  left_inv x := by cases x <;> rfl
  right_inv := by
    rintro ⟨x, ⟨n, rfl⟩ | ⟨n, rfl⟩⟩ <;> rfl
  continuous_toFun := by
    rw [continuous_induced_rng, continuous_def]
    intro U hUo
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)] at hUo
    obtain ⟨hU_up, hU_inacc⟩ := hUo
    let V : Set CoherentCounterexample :=
      (fun x ↦ match x with
        | .pos n => (⟨WithScott.toScott (.p n), Or.inl ⟨n, rfl⟩⟩ : scottMaximalSet)
        | .neg n => ⟨WithScott.toScott (.q n), Or.inr ⟨n, rfl⟩⟩) ⁻¹' (Subtype.val ⁻¹' U)
    change IsOpen V
    by_cases hemp : V = ∅
    · exact Or.inl hemp
    · by_cases hneg : (V ∩ CoherentCounterexample.negSet).Nonempty
      · obtain ⟨w, hqU, hw_neg⟩ := hneg
        cases w with
        | pos i => simp at hw_neg
        | neg i =>
        have hqi : WithScott.toScott (.q i) ∈ U := hqU
        let D : Set (WithScott ScottCounterexample) :=
          Set.range fun k : ℕ ↦ WithScott.toScott (.b i k)
        have hD_ne : D.Nonempty := ⟨WithScott.toScott (.b i 0), 0, rfl⟩
        have hD_dir : DirectedOn (· ≤ ·) D := by
          rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
          exact ⟨WithScott.toScott (.b i (max k₁ k₂)), ⟨max k₁ k₂, rfl⟩,
            ⟨rfl, le_max_left _ _⟩, ⟨rfl, le_max_right _ _⟩⟩
        have hD_lub : IsLUB D (WithScott.toScott (.q i)) := by
          refine ⟨?_, fun u hu ↦ ?_⟩
          · rintro _ ⟨k, rfl⟩
            exact Or.inl rfl
          · cases u with
            | h y =>
              cases y with
              | q m =>
                by_cases hmi : m = i
                · subst hmi; exact le_rfl
                · have hle : WithScott.toScott (ScottCounterexample.b i (m + 1)) ≤
                      WithScott.toScott (ScottCounterexample.q m) :=
                    hu ⟨m + 1, rfl⟩
                  change scottLe (.b i (m + 1)) (.q m) at hle
                  simp only [scottLe] at hle
                  rcases hle with rfl | hle'
                  · exact (hmi rfl).elim
                  · omega
              | p m =>
                have hle : WithScott.toScott (ScottCounterexample.b i (m + 1)) ≤
                    WithScott.toScott (ScottCounterexample.p m) :=
                  hu ⟨m + 1, rfl⟩
                change scottLe (.b i (m + 1)) (.p m) at hle
                simp only [scottLe] at hle
                omega
              | a j ℓ =>
                have hle : WithScott.toScott (ScottCounterexample.b i 0) ≤
                    WithScott.toScott (ScottCounterexample.a j ℓ) :=
                  hu ⟨0, rfl⟩
                cases hle
              | b j ℓ =>
                have hle : WithScott.toScott (ScottCounterexample.b i (ℓ + 1)) ≤
                    WithScott.toScott (ScottCounterexample.b j ℓ) :=
                  hu ⟨ℓ + 1, rfl⟩
                change scottLe (.b i (ℓ + 1)) (.b j ℓ) at hle
                simp only [scottLe] at hle
                omega
        obtain ⟨_, ⟨k₀, rfl⟩, hbkU⟩ := hU_inacc (Set.mem_univ D) hD_ne hD_dir hD_lub hqi
        refine Or.inr (Or.inl ?_)
        have hc_sub : Vᶜ ⊆
            ((Finset.range k₀).image CoherentCounterexample.pos : Set CoherentCounterexample) ∪
            ((Finset.range k₀).image CoherentCounterexample.neg : Set CoherentCounterexample) := by
          intro x hxV
          cases x with
          | pos m =>
            by_cases hm : m < k₀
            · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨m, Finset.mem_range.mpr hm, rfl⟩))
            · have hpmU : WithScott.toScott (.p m) ∈ U :=
                hU_up (show WithScott.toScott (ScottCounterexample.b i k₀) ≤
                  WithScott.toScott (ScottCounterexample.p m) by
                  change scottLe (.b i k₀) (.p m); simp only [scottLe]; omega) hbkU
              exact (hxV hpmU).elim
          | neg m =>
            by_cases hm : m < k₀
            · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
                ⟨m, Finset.mem_range.mpr hm, rfl⟩))
            · have hqmU : WithScott.toScott (.q m) ∈ U :=
                hU_up (show WithScott.toScott (ScottCounterexample.b i k₀) ≤
                  WithScott.toScott (ScottCounterexample.q m) by
                  change scottLe (.b i k₀) (.q m); simp only [scottLe]
                  exact Or.inr (by omega)) hbkU
              exact (hxV hqmU).elim
        exact ((Finset.finite_toSet _).union (Finset.finite_toSet _)).subset hc_sub
      · obtain ⟨x₀, hx₀V⟩ := nonempty_iff_ne_empty.mpr hemp
        have hV_pos : V ⊆ CoherentCounterexample.posSet := by
          intro x hxV
          cases x with
          | pos n => exact CoherentCounterexample.pos_mem_posSet n
          | neg n => exact (hneg ⟨.neg n, hxV, CoherentCounterexample.neg_mem_negSet n⟩).elim
        have hx₀_pos := hV_pos hx₀V
        cases x₀ with
        | neg i => simp at hx₀_pos
        | pos i =>
        have hpi : WithScott.toScott (.p i) ∈ U := hx₀V
        let D : Set (WithScott ScottCounterexample) :=
          Set.range fun k : ℕ ↦ WithScott.toScott (.a i k)
        have hD_ne : D.Nonempty := ⟨WithScott.toScott (.a i 0), 0, rfl⟩
        have hD_dir : DirectedOn (· ≤ ·) D := by
          rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
          exact ⟨WithScott.toScott (.a i (max k₁ k₂)), ⟨max k₁ k₂, rfl⟩,
            ⟨rfl, le_max_left _ _⟩, ⟨rfl, le_max_right _ _⟩⟩
        have hD_lub : IsLUB D (WithScott.toScott (.p i)) := by
          refine ⟨?_, fun u hu ↦ ?_⟩
          · rintro _ ⟨k, rfl⟩
            exact Or.inl rfl
          · cases u with
            | h y =>
              cases y with
              | p m =>
                by_cases hmi : m = i
                · subst hmi; exact le_rfl
                · have hle : WithScott.toScott (ScottCounterexample.a i (m + 1)) ≤
                      WithScott.toScott (ScottCounterexample.p m) :=
                    hu ⟨m + 1, rfl⟩
                  change scottLe (.a i (m + 1)) (.p m) at hle
                  simp only [scottLe] at hle
                  rcases hle with rfl | hle'
                  · exact (hmi rfl).elim
                  · omega
              | q m =>
                have hle : WithScott.toScott (ScottCounterexample.a i 0) ≤
                    WithScott.toScott (ScottCounterexample.q m) :=
                  hu ⟨0, rfl⟩
                cases hle
              | b j ℓ =>
                have hle : WithScott.toScott (ScottCounterexample.a i 0) ≤
                    WithScott.toScott (ScottCounterexample.b j ℓ) :=
                  hu ⟨0, rfl⟩
                cases hle
              | a j ℓ =>
                have hle : WithScott.toScott (ScottCounterexample.a i (ℓ + 1)) ≤
                    WithScott.toScott (ScottCounterexample.a j ℓ) :=
                  hu ⟨ℓ + 1, rfl⟩
                change scottLe (.a i (ℓ + 1)) (.a j ℓ) at hle
                simp only [scottLe] at hle
                omega
        obtain ⟨_, ⟨k₀, rfl⟩, hakU⟩ := hU_inacc (Set.mem_univ D) hD_ne hD_dir hD_lub hpi
        refine Or.inr (Or.inr ⟨hV_pos, ?_⟩)
        have hdiff_sub : CoherentCounterexample.posSet \ V ⊆
            ((Finset.range k₀).image CoherentCounterexample.pos : Set CoherentCounterexample) := by
          rintro x ⟨hxpos, hmV⟩
          cases x with
          | neg m => simp at hxpos
          | pos m =>
          by_cases hm : m < k₀
          · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, Finset.mem_range.mpr hm, rfl⟩)
          · have hpmU : WithScott.toScott (.p m) ∈ U :=
              hU_up (show WithScott.toScott (ScottCounterexample.a i k₀) ≤
                WithScott.toScott (ScottCounterexample.p m) by
                change scottLe (.a i k₀) (.p m); simp only [scottLe]; exact Or.inr (by omega)) hakU
            exact (hmV hpmU).elim
        exact (Finset.finite_toSet _).subset hdiff_sub
  continuous_invFun := by
    rw [continuous_def]
    intro V hVo
    let toF : CoherentCounterexample → scottMaximalSet := fun
      | .pos n => ⟨WithScott.toScott (.p n), Or.inl ⟨n, rfl⟩⟩
      | .neg n => ⟨WithScott.toScott (.q n), Or.inr ⟨n, rfl⟩⟩
    have hpre : (fun x : scottMaximalSet ↦ match WithScott.ofScott x.1 with
        | .p n => CoherentCounterexample.pos n
        | .q n => CoherentCounterexample.neg n
        | .a _ _ => CoherentCounterexample.pos 0
        | .b _ _ => CoherentCounterexample.pos 0) ⁻¹' V = toF '' V := by
      ext ⟨x, hxM⟩
      rcases hxM with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · simp only [mem_preimage, WithScott.ofScott_toScott, mem_image]
        constructor
        · intro h
          exact ⟨.pos n, h, rfl⟩
        · rintro ⟨y, hy, h⟩
          have hval := congrArg (fun z : scottMaximalSet ↦ WithScott.ofScott z.1) h
          cases y <;> cases hval
          exact hy
      · simp only [mem_preimage, WithScott.ofScott_toScott, mem_image]
        constructor
        · intro h
          exact ⟨.neg n, h, rfl⟩
        · rintro ⟨y, hy, h⟩
          have hval := congrArg (fun z : scottMaximalSet ↦ WithScott.ofScott z.1) h
          cases y <;> cases hval
          exact hy
    rw [hpre]
    rcases hVo with rfl | hVc | ⟨hVpos, hVfin⟩
    · simp
    · let F : Set (WithScott ScottCounterexample) :=
        (fun
          | .pos n => WithScott.toScott (.p n)
          | .neg n => WithScott.toScott (.q n)) '' Vᶜ
      have hFo : IsOpen ((lowerClosure F : Set (WithScott ScottCounterexample))ᶜ) :=
        isOpen_compl_lowerClosure_of_finite (hVc.image _)
      rw [isOpen_induced_iff]
      refine ⟨(lowerClosure F : Set (WithScott ScottCounterexample))ᶜ, hFo, ?_⟩
      ext ⟨x, hxM⟩
      rcases hxM with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · simp only [mem_preimage, mem_compl_iff, F, mem_image]
        constructor
        · intro hnot
          refine ⟨.pos n, ?_, rfl⟩
          by_contra hmem
          apply hnot
          refine ⟨WithScott.toScott (.p n), ⟨.pos n, hmem, rfl⟩, le_rfl⟩
        · rintro ⟨y, hyV, h⟩
          have hval := congrArg (fun z : scottMaximalSet ↦ WithScott.ofScott z.1) h
          cases y <;> cases hval
          rintro ⟨_, ⟨z, hzVc, rfl⟩, hle⟩
          have heq := (scottMaximal_le_iff (Or.inl ⟨n, rfl⟩)).mp hle
          cases z <;> cases heq
          exact hzVc hyV
      · simp only [mem_preimage, mem_compl_iff, F, mem_image]
        constructor
        · intro hnot
          refine ⟨.neg n, ?_, rfl⟩
          by_contra hmem
          apply hnot
          refine ⟨WithScott.toScott (.q n), ⟨.neg n, hmem, rfl⟩, le_rfl⟩
        · rintro ⟨y, hyV, h⟩
          have hval := congrArg (fun z : scottMaximalSet ↦ WithScott.ofScott z.1) h
          cases y <;> cases hval
          rintro ⟨_, ⟨z, hzVc, rfl⟩, hle⟩
          have heq := (scottMaximal_le_iff (Or.inr ⟨n, rfl⟩)).mp hle
          cases z <;> cases heq
          exact hzVc hyV
    · let G : Set (WithScott ScottCounterexample) :=
        (fun
          | .pos n => WithScott.toScott (.p n)
          | .neg n => WithScott.toScott (.q n)) '' (CoherentCounterexample.posSet \ V)
      let U_G : Set (WithScott ScottCounterexample) :=
        {x | (∃ i k, x = WithScott.toScott (.a i k)) ∨ (∃ n, x = WithScott.toScott (.p n))} \
          lowerClosure G
      have hU_Go : IsOpen U_G := by
        rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := Set.univ)]
        refine ⟨?_, ?_⟩
        · intro x y hxy hxUG
          refine ⟨?_, fun hyG ↦ hxUG.2 ((lowerClosure G).lower hxy hyG)⟩
          rcases hxUG.1 with ⟨i, k, rfl⟩ | ⟨n, rfl⟩
          · cases y with
            | h y =>
              change ScottCounterexample.a i k ≤ y at hxy
              cases y <;> simp only [LE.le, scottLe] at hxy
              · exact Or.inr ⟨_, rfl⟩
              · exact Or.inl ⟨_, _, rfl⟩
          · cases y with
            | h y =>
              change ScottCounterexample.p n ≤ y at hxy
              cases y <;> simp only [LE.le, scottLe] at hxy
              subst hxy
              exact Or.inr ⟨_, rfl⟩
        · intro D _ hD_ne hD_dir s hs_lub hsUG
          rcases hsUG.1 with ⟨i, k, rfl⟩ | ⟨n, rfl⟩
          · exact ⟨WithScott.toScott (.a i k), mem_of_isLUB_a hD_ne hs_lub, hsUG⟩
          · by_cases hpnD : WithScott.toScott (.p n) ∈ D
            · exact ⟨WithScott.toScott (.p n), hpnD, hsUG⟩
            · classical
              let M : ℕ :=
                (hVfin.toFinset.sup fun x ↦ match x with | .pos m => m | .neg _ => 0) + 1
              obtain ⟨k, hkM, hakD⟩ := exists_a_ge_mem_of_isLUB_p (N := M) hs_lub hpnD
              refine ⟨WithScott.toScott (.a n k), hakD, Or.inl ⟨n, k, rfl⟩, ?_⟩
              intro hakG
              obtain ⟨g, hgG, hle⟩ := mem_lowerClosure.mp hakG
              obtain ⟨z, hzDiff, rfl⟩ := hgG
              cases z with
              | neg m =>
                exact CoherentCounterexample.neg_notMem_posSet m hzDiff.1
              | pos m =>
                change scottLe (.a n k) (.p m) at hle
                simp only [scottLe] at hle
                rcases hle with rfl | hkm
                · exact hsUG.2 (subset_lowerClosure
                    ⟨.pos m, hzDiff, rfl⟩)
                · have hm_le : m ≤ M - 1 := by
                    have hmem : CoherentCounterexample.pos m ∈ hVfin.toFinset :=
                      hVfin.mem_toFinset.mpr hzDiff
                    exact Finset.le_sup (f := fun x ↦ match x with | .pos m => m | .neg _ => 0) hmem
                  omega
      rw [isOpen_induced_iff]
      refine ⟨U_G, hU_Go, ?_⟩
      ext ⟨x, hxM⟩
      rcases hxM with ⟨n, rfl⟩ | ⟨n, rfl⟩
      · simp only [mem_preimage, U_G, Set.mem_sdiff, mem_ofPred_eq, G, mem_image]
        constructor
        · rintro ⟨_, hnotG⟩
          refine ⟨.pos n, ?_, rfl⟩
          by_contra hnV
          apply hnotG
          refine ⟨WithScott.toScott (.p n), ⟨.pos n, ⟨CoherentCounterexample.pos_mem_posSet n, hnV⟩,
            rfl⟩, le_rfl⟩
        · rintro ⟨y, hyV, h⟩
          have hval := congrArg (fun z : scottMaximalSet ↦ WithScott.ofScott z.1) h
          cases y <;> cases hval
          refine ⟨Or.inr ⟨n, rfl⟩, ?_⟩
          rintro ⟨_, ⟨z, ⟨_, hzV⟩, rfl⟩, hle⟩
          have heq := (scottMaximal_le_iff (Or.inl ⟨n, rfl⟩)).mp hle
          cases z <;> cases heq
          exact hzV hyV
      · simp only [mem_preimage, U_G, Set.mem_sdiff, mem_ofPred_eq, mem_image]
        constructor
        · rintro ⟨h1, _⟩
          rcases h1 with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
        · rintro ⟨y, hyV, h⟩
          have hval := congrArg (fun z : scottMaximalSet ↦ WithScott.ofScott z.1) h
          cases y <;> cases hval
          exact (CoherentCounterexample.neg_notMem_posSet n (hVpos hyV)).elim

end Papers.arxiv_2607_05828
