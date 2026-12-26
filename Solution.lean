/-
Copyright 2026 Hong Haomiao (洪浩淼). Formalized by Gemini Neon.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

@[expose] public section

open SimpleGraph

namespace EnomotoOtaConjecture

/--
A finite simple graph `G` satisfies the **Ore degree-sum condition** `σ₂(G) ≥ b` if every pair
of distinct non-adjacent vertices has degree sum at least `b`.
-/
def OreDegreeCondition {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (b : ℕ) : Prop :=
  ∀ ⦃u v : V⦄, u ≠ v → ¬ G.Adj u v → b ≤ G.degree u + G.degree v

/--
A family of vertex sequences `p : (i : Fin k) → Fin (m i) → V` is an **endvertex path partition**
of `G` with prescribed start vertices `v : Fin k → V` and positive orders `m : Fin k → ℕ` if:
1. each sequence starts at `v i`,
2. consecutive vertices in each sequence are adjacent in `G`, and
3. the combined map `(i, j) ↦ p i j` is a bijection onto `V` (so the sequences form `k`
   vertex-disjoint simple paths partitioning `V`).
-/
def IsEndvertexPathPartition {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (v : Fin k → V) (m : Fin k → ℕ) (hm : ∀ i, 0 < m i)
    (p : (i : Fin k) → Fin (m i) → V) : Prop :=
  (∀ i, p i ⟨0, hm i⟩ = v i) ∧
  (∀ i (j : ℕ) (hj : j + 1 < m i),
    G.Adj (p i ⟨j, Nat.lt_of_succ_lt hj⟩) (p i ⟨j + 1, hj⟩)) ∧
  Function.Bijective (fun x : Σ i : Fin k, Fin (m i) => p x.1 x.2)

/-! ### Hamiltonian cycles and Ore's theorem ($n \ge 3$) -/

private def IsHamCycle {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : Fin (Fintype.card V) → V) : Prop :=
  Function.Bijective c ∧
  ∀ i : Fin (Fintype.card V),
    G.Adj (c i) (c ⟨(i.1 + 1) % Fintype.card V, Nat.mod_lt _ (Nat.pos_of_ne_zero (by
      intro h0
      have := i.2
      omega))⟩)

private def missingEdges {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2).card

private def addEdgeGraph {V : Type*} (G : SimpleGraph V) {u w : V} (huw : u ≠ w) :
    SimpleGraph V :=
  { Adj := fun x y => G.Adj x y ∨ (x = u ∧ y = w) ∨ (x = w ∧ y = u)
    symm := ⟨by
      intro x y h
      rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    loopless := ⟨by
      intro x h
      rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact G.loopless.irrefl x h
      · exact huw h
      · exact huw h.symm⟩ }

private lemma ore_crossover {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V)
    (q : Fin (Fintype.card V) → V) (hqbij : Function.Bijective q)
    (hqadj : ∀ (j : ℕ) (hj : j + 1 < Fintype.card V),
      G.Adj (q ⟨j, Nat.lt_of_succ_lt hj⟩) (q ⟨j + 1, hj⟩))
    (hdeg : Fintype.card V ≤ G.degree (q ⟨0, by omega⟩) + G.degree (q ⟨Fintype.card V - 1, by omega⟩)) :
    ∃ c : Fin (Fintype.card V) → V, IsHamCycle G c := by
  let n := Fintype.card V
  let u := q ⟨0, by omega⟩
  let w := q ⟨n - 1, by omega⟩
  let A : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj u (q ⟨i.1 + 1, by omega⟩)
  let B : Finset (Fin (n - 1)) :=
    Finset.univ.filter fun i => G.Adj (q ⟨i.1, by omega⟩) w
  have hAcard : G.degree u ≤ A.card := by
    rw [SimpleGraph.degree]
    let f : Fin (n - 1) → V := fun i => q ⟨i.1 + 1, by omega⟩
    have hsub : G.neighborFinset u ⊆ A.image f := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hqbij.2 x
      have hj0 : j.1 ≠ 0 := by
        intro h0
        have hjeq : j = ⟨0, by omega⟩ := Fin.ext h0
        rw [hjeq] at hx
        exact G.loopless.irrefl u hx
      refine Finset.mem_image.mpr ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
      · simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin (Fintype.card V)) = j := Fin.ext (by dsimp; omega)
        rwa [hidx]
      · dsimp only [f]; congr 1; exact Fin.ext (by dsimp; omega)
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hBcard : G.degree w ≤ B.card := by
    rw [SimpleGraph.degree]
    let f : Fin (n - 1) → V := fun i => q ⟨i.1, by omega⟩
    have hsub : G.neighborFinset w ⊆ B.image f := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      obtain ⟨j, rfl⟩ := hqbij.2 x
      have hjn : j.1 ≠ n - 1 := by
        intro hne
        have hjeq : j = ⟨n - 1, by omega⟩ := Fin.ext hne
        rw [hjeq] at hx
        exact G.loopless.irrefl w hx
      refine Finset.mem_image.mpr ⟨⟨j.1, by omega⟩, ?_, ?_⟩
      · simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx.symm
      · dsimp only [f]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hinter : (A ∩ B).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have h1 := Finset.card_union_add_card_inter A B
    rw [hempty, Finset.card_empty, add_zero] at h1
    have h2 : (A ∪ B).card ≤ n - 1 := by
      calc (A ∪ B).card ≤ (Finset.univ : Finset (Fin (n - 1))).card :=
            Finset.card_le_card (Finset.subset_univ _)
        _ = n - 1 := by simp
    have hdeg' : n ≤ G.degree u + G.degree w := hdeg
    omega
  obtain ⟨i, hi⟩ := hinter
  rw [Finset.mem_inter] at hi
  have hiA : G.Adj u (q ⟨i.1 + 1, by omega⟩) := (Finset.mem_filter.mp hi.1).2
  have hiB : G.Adj (q ⟨i.1, by omega⟩) w := (Finset.mem_filter.mp hi.2).2
  let σ : Fin (Fintype.card V) → Fin (Fintype.card V) := fun k =>
    if hk : k.1 ≤ i.1 then k else ⟨n + i.1 - k.1, by omega⟩
  have hσ_inv : Function.Involutive σ := by
    intro k
    by_cases hk : k.1 ≤ i.1
    · simp [σ, hk]
    · have hgt : ¬ (n + i.1 - k.1 ≤ i.1) := by omega
      simp only [σ, hk, ↓reduceDIte, hgt]
      exact Fin.ext (by dsimp; omega)
  refine ⟨q ∘ σ, hqbij.comp hσ_inv.bijective, ?_⟩
  intro k
  have hk_lt_n : k.1 < n := k.2
  have hi_lt : i.1 < n - 1 := i.2
  by_cases hk_last : k.1 = n - 1
  · have hmod : (k.1 + 1) % Fintype.card V = 0 := by
      show (k.1 + 1) % n = 0
      rw [hk_last, show n - 1 + 1 = n by omega, Nat.mod_self]
    have hnext : (⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) =
        ⟨0, by omega⟩ := Fin.ext hmod
    rw [Function.comp_apply, Function.comp_apply, hnext]
    have hk_gt : ¬ (k.1 ≤ i.1) := by omega
    have h0_le : (0 : ℕ) ≤ i.1 := Nat.zero_le _
    simp only [σ, hk_gt, h0_le, ↓reduceDIte]
    have hidx : (⟨n + i.1 - k.1, by omega⟩ : Fin (Fintype.card V)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    exact hiA.symm
  · have hmod : (k.1 + 1) % Fintype.card V = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
    have hnext : (⟨(k.1 + 1) % Fintype.card V, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) =
        ⟨k.1 + 1, by omega⟩ := Fin.ext hmod
    rw [Function.comp_apply, Function.comp_apply, hnext]
    by_cases hk_lt : k.1 < i.1
    · have hk1 : k.1 ≤ i.1 := by omega
      have hk2 : k.1 + 1 ≤ i.1 := by omega
      simp only [σ, hk1, hk2, ↓reduceDIte]
      exact hqadj k.1 (by omega)
    · by_cases hk_eq : k.1 = i.1
      · have hk1 : k.1 ≤ i.1 := by omega
        have hk2 : ¬ (k.1 + 1 ≤ i.1) := by omega
        simp only [σ, hk1, hk2, ↓reduceDIte]
        have hidx1 : k = ⟨i.1, by omega⟩ := Fin.ext hk_eq
        have hidx2 : (⟨n + i.1 - (k.1 + 1), by omega⟩ : Fin (Fintype.card V)) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hidx2, show q k = q ⟨i.1, by omega⟩ from congrArg q hidx1]
        exact hiB
      · have hk1 : ¬ (k.1 ≤ i.1) := by omega
        have hk2 : ¬ (k.1 + 1 ≤ i.1) := by omega
        simp only [σ, hk1, hk2, ↓reduceDIte]
        have hadj := hqadj (n + i.1 - (k.1 + 1)) (by omega)
        have hidx : (⟨n + i.1 - (k.1 + 1) + 1, by omega⟩ : Fin (Fintype.card V)) =
            ⟨n + i.1 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hidx] at hadj
        exact hadj.symm

private lemma ore_hamiltonian_cycle {V : Type*} [Fintype V] [DecidableEq V]
    (hn : 3 ≤ Fintype.card V) :
    ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      missingEdges G = k → OreDegreeCondition G (Fintype.card V) →
      ∃ c : Fin (Fintype.card V) → V, IsHamCycle G c := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G _ hmk hore
    set n := Fintype.card V
    by_cases hcomp : ∀ u w : V, u ≠ w → G.Adj u w
    · let e := (Fintype.equivFin V).symm
      refine ⟨e, e.bijective, fun i => hcomp _ _ (e.injective.ne ?_)⟩
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      by_cases hi : i.1 + 1 < n
      · rw [Nat.mod_eq_of_lt hi] at hval; omega
      · have hi' : i.1 + 1 = n := by omega
        rw [hi', Nat.mod_self] at hval
        omega
    · push Not at hcomp
      obtain ⟨u, w, huw, hnotadj⟩ := hcomp
      let G' : SimpleGraph V := addEdgeGraph G huw
      classical
      have hG'sub : ∀ x y, G.Adj x y → G'.Adj x y := fun _ _ h => Or.inl h
      have hG'deg : ∀ x, G.degree x ≤ G'.degree x := by
        intro x
        rw [SimpleGraph.degree, SimpleGraph.degree]
        exact Finset.card_le_card fun y hy => by
          rw [SimpleGraph.mem_neighborFinset] at hy ⊢
          exact hG'sub x y hy
      have hore' : OreDegreeCondition G' n := by
        intro x y hxy hnot
        have hnotG : ¬ G.Adj x y := fun h => hnot (hG'sub x y h)
        have h := hore hxy hnotG
        have hx := hG'deg x
        have hy := hG'deg y
        omega
      have hmk' : missingEdges G' < k := by
        rw [← hmk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun p hp => ?_, fun heq => ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, fun h => hp.2 (hG'sub p.1 p.2 h)⟩
        · have hmem : (u, w) ∈ Finset.univ.filter fun p : V × V => p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 := by
            simp [huw, hnotadj]
          rw [← heq] at hmem
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact hmem.2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      obtain ⟨c, hcbij, hcadj⟩ := ih (missingEdges G') hmk' G' rfl hore'
      by_cases huses : ∀ i : Fin n, G.Adj (c i) (c ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)
      · exact ⟨c, hcbij, huses⟩
      · push Not at huses
        obtain ⟨i₀, hi₀⟩ := huses
        have hi₀' := hcadj i₀
        have heq_uw :
            (c i₀ = u ∧ c ⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = w) ∨
            (c i₀ = w ∧ c ⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ = u) := by
          rcases hi₀' with h | h | h
          · exact (hi₀ h).elim
          · exact Or.inl h
          · exact Or.inr h
        let rot : Fin n → Fin n := fun j => ⟨(i₀.1 + 1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
        have hrot_bij : Function.Bijective rot := by
          refine (Fintype.bijective_iff_injective_and_card rot).mpr ⟨?_, rfl⟩
          intro j₁ j₂ h
          have hval : (i₀.1 + 1 + j₁.1) % n = (i₀.1 + 1 + j₂.1) % n := congrArg Fin.val h
          apply Fin.ext
          have h1 : (i₀.1 + 1 + j₁.1) ≡ (i₀.1 + 1 + j₂.1) [MOD n] := hval
          have h2 : j₁.1 ≡ j₂.1 [MOD n] := Nat.ModEq.add_left_cancel' (i₀.1 + 1) h1
          rwa [Nat.ModEq, Nat.mod_eq_of_lt j₁.2, Nat.mod_eq_of_lt j₂.2] at h2
        let q : Fin n → V := c ∘ rot
        have hqbij : Function.Bijective q := hcbij.comp hrot_bij
        have hqadj : ∀ (j : ℕ) (hj : j + 1 < n),
            G.Adj (q ⟨j, Nat.lt_of_succ_lt hj⟩) (q ⟨j + 1, hj⟩) := by
          intro j hj
          let r : Fin n := rot ⟨j, Nat.lt_of_succ_lt hj⟩
          have hr_next : rot ⟨j + 1, hj⟩ = ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext
            simp only [rot, r, Nat.mod_add_mod, Nat.add_assoc]
          have hr_ne : r ≠ i₀ := by
            intro hreq
            have hval : (i₀.1 + 1 + j) % n = i₀.1 := congrArg Fin.val hreq
            have h1 : (i₀.1 + 1 + j) ≡ i₀.1 [MOD n] := by
              rw [Nat.ModEq, hval, Nat.mod_eq_of_lt i₀.2]
            have h2 : i₀.1 + (1 + j) ≡ i₀.1 + 0 [MOD n] := by simpa [Nat.add_assoc] using h1
            have h3 : 1 + j ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' i₀.1 h2
            rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h3
            omega
          have hnext_ne_i0 : (⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₀ →
              r ≠ ⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
            intro hnext hru
            have hv1 : (r.1 + 1) % n = i₀.1 := congrArg Fin.val hnext
            have hv2 : r.1 = (i₀.1 + 1) % n := congrArg Fin.val hru
            rw [hv2, Nat.mod_add_mod] at hv1
            have h1 : i₀.1 + 2 ≡ i₀.1 + 0 [MOD n] := by
              change (i₀.1 + 2) % n = (i₀.1 + 0) % n
              simpa [Nat.add_assoc, Nat.mod_eq_of_lt i₀.2] using hv1
            have h2 : 2 ≡ 0 [MOD n] := Nat.ModEq.add_left_cancel' i₀.1 h1
            rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at h2
            omega
          have hadj' : G'.Adj (c r) (c ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩) := hcadj r
          rw [show q ⟨j, Nat.lt_of_succ_lt hj⟩ = c r from rfl,
              show q ⟨j + 1, hj⟩ = c ⟨(r.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ from congrArg c hr_next]
          rcases hadj' with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h
          · exfalso
            rcases heq_uw with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · exact hr_ne (hcbij.1 (h1.trans hc1.symm))
            · exact hnext_ne_i0 (hcbij.1 (h2.trans hc1.symm)) (hcbij.1 (h1.trans hc2.symm))
          · exfalso
            rcases heq_uw with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
            · exact hnext_ne_i0 (hcbij.1 (h2.trans hc1.symm)) (hcbij.1 (h1.trans hc2.symm))
            · exact hr_ne (hcbij.1 (h1.trans hc1.symm))
        have hq0 : q ⟨0, by omega⟩ = c ⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ := by
          simp [q, rot]
        have hqlast : q ⟨n - 1, by omega⟩ = c i₀ := by
          simp only [q, Function.comp_apply, rot]
          congr 1
          apply Fin.ext
          dsimp only
          have : i₀.1 + 1 + (n - 1) = i₀.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt i₀.2]
        have hdeg : n ≤ G.degree (q ⟨0, by omega⟩) + G.degree (q ⟨n - 1, by omega⟩) := by
          rw [hq0, hqlast]
          rcases heq_uw with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
          · rw [hc1, hc2, add_comm]
            exact hore huw hnotadj
          · rw [hc1, hc2]
            exact hore huw hnotadj
        exact ore_crossover G hn q hqbij hqadj hdeg

/--
**The $k = 1$ case (Ore 1960):** Every graph on $n \ge 1$ vertices with $\sigma_2(G) \ge n$
admits a Hamiltonian path starting at any prescribed vertex.
-/
theorem enomoto_ota_conjecture.variants.k_eq_one :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (v : Fin 1 → V) (m : Fin 1 → ℕ) (hm : ∀ i, 0 < m i),
      (∑ i, m i = Fintype.card V) →
      OreDegreeCondition G (Fintype.card V) →
      ∃ p : (i : Fin 1) → Fin (m i) → V,
        IsEndvertexPathPartition G v m hm p := by
  intro V _ G _ v m hm hsum hore
  classical
  have hm0 : m 0 = Fintype.card V := by simpa using hsum
  set n := Fintype.card V
  have hn1 : 1 ≤ n := by have := hm 0; omega
  by_cases h1 : n = 1
  · refine ⟨fun _ _ => v 0, fun i => by rw [Subsingleton.elim i 0], fun i j hj => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; omega, ?_⟩
    constructor
    · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ _
      have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
      have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
      subst hi1; subst hi2
      congr 1; exact Fin.ext (by omega)
    · intro x
      have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      exact ⟨⟨0, ⟨0, hm 0⟩⟩, Subsingleton.elim _ _⟩
  · by_cases h2 : n = 2
    · obtain ⟨w, hwne⟩ : ∃ w : V, w ≠ v 0 := by
        by_contra hall
        push Not at hall
        have hle : Fintype.card V ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun a b => (hall a).trans (hall b).symm
        omega
      have hall : ∀ x : V, x = v 0 ∨ x = w := by
        intro x
        by_contra hneither
        push Not at hneither
        have h3 : 3 ≤ Fintype.card V := by
          have hsub : ({v 0, w, x} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
          have hcard : ({v 0, w, x} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
            · simp [hneither.2.symm]
            · simp [hwne.symm, hneither.1.symm]
          calc 3 = ({v 0, w, x} : Finset V).card := hcard.symm
            _ ≤ Finset.univ.card := Finset.card_le_card hsub
            _ = Fintype.card V := Finset.card_univ
        omega
      have hadj : G.Adj (v 0) w := by
        by_contra hnot
        have hdeg0 : ∀ x : V, G.degree x = 0 := fun x => by
          rw [SimpleGraph.degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          rcases hall x with rfl | rfl <;> rcases hall y with rfl | rfl
          · exact G.loopless.irrefl _ hy
          · exact hnot hy
          · exact hnot hy.symm
          · exact G.loopless.irrefl _ hy
        have h := hore hwne.symm hnot
        rw [hdeg0, hdeg0] at h
        omega
      refine ⟨fun _ j => if j.1 = 0 then v 0 else w, fun i => by
        rw [Subsingleton.elim i 0]; rfl, fun i j hj => by
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        have hj0 : j = 0 := by omega
        subst hj0
        simpa using hadj, ?_⟩
      constructor
      · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
        have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
        subst hi1; subst hi2
        dsimp only at h
        by_cases hj1 : j₁.1 = 0 <;> by_cases hj2 : j₂.1 = 0
        · congr 1; exact Fin.ext (by omega)
        · simp [hj1, hj2] at h; exact (hwne h.symm).elim
        · simp [hj1, hj2] at h; exact (hwne h).elim
        · congr 1; exact Fin.ext (by omega)
      · intro x
        rcases hall x with rfl | rfl
        · exact ⟨⟨0, ⟨0, hm 0⟩⟩, by simp⟩
        · exact ⟨⟨0, ⟨1, by omega⟩⟩, by simp⟩
    · have hn3 : 3 ≤ n := by omega
      obtain ⟨c, hcbij, hcadj⟩ := ore_hamiltonian_cycle hn3 (missingEdges G) G rfl hore
      obtain ⟨i₀, hi₀⟩ := hcbij.2 (v 0)
      let p : (i : Fin 1) → Fin (m i) → V := fun _ j =>
        c ⟨(i₀.1 + j.1) % n, Nat.mod_lt _ (by omega)⟩
      refine ⟨p, ?_, ?_, ?_⟩
      · intro i
        rw [Subsingleton.elim i 0]
        dsimp only [p]
        have hidx : (⟨(i₀.1 + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) = i₀ :=
          Fin.ext (by simpa using Nat.mod_eq_of_lt i₀.2)
        rw [hidx, hi₀]
      · intro i j hj
        have hi : i = 0 := Subsingleton.elim i 0
        subst hi
        dsimp only [p]
        have hstep := hcadj ⟨(i₀.1 + j) % n, Nat.mod_lt _ (by omega)⟩
        have hidx : (⟨((i₀.1 + j) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin (Fintype.card V)) =
            ⟨(i₀.1 + (j + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
          apply Fin.ext
          dsimp only
          rw [Nat.mod_add_mod, Nat.add_assoc]
        rwa [hidx] at hstep
      · constructor
        · rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
          have hi1 : i₁ = 0 := Subsingleton.elim i₁ 0
          have hi2 : i₂ = 0 := Subsingleton.elim i₂ 0
          subst hi1; subst hi2
          have hfin := hcbij.1 h
          have hval : (i₀.1 + j₁.1) % n = (i₀.1 + j₂.1) % n := congrArg Fin.val hfin
          have hmod : j₁.1 ≡ j₂.1 [MOD n] := Nat.ModEq.add_left_cancel' i₀.1 hval
          rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
          congr 1; exact Fin.ext hmod
        · intro x
          obtain ⟨k, rfl⟩ := hcbij.2 x
          let jval := (k.1 + n - i₀.1) % n
          refine ⟨⟨0, ⟨jval, by have := Nat.mod_lt (k.1 + n - i₀.1) (show 0 < n by omega); omega⟩⟩, ?_⟩
          simp only [p, jval]
          congr 1
          apply Fin.ext
          dsimp only
          rw [Nat.add_mod_mod]
          have : i₀.1 + (k.1 + n - i₀.1) = k.1 + n := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]

end EnomotoOtaConjecture
