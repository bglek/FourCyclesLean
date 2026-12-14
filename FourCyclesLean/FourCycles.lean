/-!
# Four-cycles in round-robin schedules

Theorems 1 and 5 and Proposition 6 of the paper, in Lean 4.33.0.
Only the default Lean imports are used.
Run with `lean FourCycles.lean`. No packages or input files are required.

The graph theorem is FourCycles.spectrum. For the sports results see
FourCycles.Season.single_court, .repeating_fair and .sharing below.
CyclicFactorization asks for a perfect matching in every round, unique
coverage of each pair, and a square of four distinct vertices at every
vertex for every consecutive pair of rounds, including the closing pair.

The intermediate predicate Doubling.Good expresses squares by commutation.
The equivalence of the two definitions is proved in FourCycles.graph_iff.
After the two small examples, doubling, relabeling and the counting argument,
the key ingredients are

* Ordering.exceptionalPlan, a direct cyclic order for m = 6k+3, k ≥ 1,
  in place of the paper's general extension of the linear forest
* Ordering.easyPlan, the linear construction when m is coprime to six
* Partners.laws, the actual perfect matchings, coverage and insertion rules
* Assembly.assemble, the conversion from a plan to 4m-1 rounds

Timed.Optimal measures every prefix of a season and both opponents'
actual time since last appearance. Timed.Repeats treats arbitrary future
seasons. The proof of necessity uses the parity of the two debut slots
feeding each game of round two. The paper's count recurrence is also
verified separately in scheduling_parity.

Blocks.blocks constructs ordered games for each assignment of signs.
Float.balance proves the discrepancy lemma by integral elimination and
rounding with a common denominator. Season.score relates the signed row
sums to the games in which a player actually had longer or shorter rest.
The last game of each player's season is counted and the debut is tied.
Example.table checks the displayed eight-team schedule. Its signed
rest differences are computed in Example.imbalance.

Background and the order-12 certificate are from Dinitz, Dukes and Stinson,
Electronic Journal of Combinatorics 12 (2005), R1, Figure 1 and Section 5.
-/

/-!
The small orders and the doubling construction for cyclically compatible
one-factorizations, in partner-map form. The size parameter encodes the
number of rounds as n - 1. The base cases use Fin n, and the construction
takes two disjoint copies of the given vertex set.
-/

namespace Doubling

def Good {V : Type} (n : Nat) (f : Nat → V → V) : Prop :=
  (∀ i, i < n-1 → ∀ x, f i (f i x) = x ∧ f i x ≠ x) ∧
  (∀ x y, x ≠ y → ∃ i, i < n-1 ∧ f i x = y ∧ ∀ j, j < n-1 → f j x = y → j = i) ∧
  (∀ i, i < n-1 → ∀ x, f i (f (if i+1 = n-1 then 0 else i+1) x) =
    f (if i+1 = n-1 then 0 else i+1) (f i x))

/-- Vertical edges in slot 0, then crossed and uncrossed lifts alternately. -/
def doubled {V : Type} (f : Nat → V → V) (i : Nat) (v : V × Bool) : V × Bool :=
  if i = 0 then (v.1, !(v.2))
  else (f ((i-1)/2) v.1, if i % 2 = 0 then v.2 else !(v.2))

variable {V : Type}

@[simp] theorem vertical (f : Nat → V → V) (v : V × Bool) :
    doubled f 0 v = (v.1, !(v.2)) := by
  simp [doubled]

@[simp] theorem crossed (f : Nat → V → V) (k : Nat) (v : V × Bool) :
    doubled f (2*k+1) v = (f k v.1, !(v.2)) := by
  have hp : 2*k+1 ≠ 0 := by omega
  have hi : (2*k+1-1)/2 = k := by omega
  have ho : (2*k+1) % 2 ≠ 0 := by omega
  simp only [doubled, if_neg hp, hi, if_neg ho]

@[simp] theorem uncrossed (f : Nat → V → V) (k : Nat) (v : V × Bool) :
    doubled f (2*k+2) v = (f k v.1, v.2) := by
  have hp : 2*k+2 ≠ 0 := by omega
  have hi : (2*k+2-1)/2 = k := by omega
  have he : (2*k+2) % 2 = 0 := by omega
  simp only [doubled, if_neg hp, hi, he, if_true]

private theorem slots {i n : Nat} (hi : i < 2*n-1) :
    i = 0 ∨ (∃ k, k < n-1 ∧ i = 2*k+1) ∨ (∃ k, k < n-1 ∧ i = 2*k+2) := by
  by_cases h : i = 0
  · exact Or.inl h
  by_cases h' : i % 2 = 0
  · exact Or.inr (Or.inr ⟨(i-1)/2, by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨(i-1)/2, by omega, by omega⟩)

private theorem flip_of_ne {b c : Bool} (h : b ≠ c) : (!b) = c := by
  cases b <;> cases c <;> simp_all

private theorem vertical_commutes (f : Nat → V → V) (j : Nat) (w : V × Bool) :
    doubled f 0 (doubled f j w) = doubled f j (doubled f 0 w) := by
  by_cases hj : j = 0
  · subst j
    rfl
  by_cases he : j % 2 = 0 <;> simp [doubled, hj, he]

theorem good_double {n : Nat} {f : Nat → V → V} (hn : 1 ≤ n) (hf : Good n f) :
    Good (2*n) (doubled f) := by
  obtain ⟨hm, hu, hc⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro i hi w
    obtain ⟨x, b⟩ := w
    rcases slots hi with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · subst i
      cases b <;> simp
    · subst i
      obtain ⟨hs, ht⟩ := hm k hk x
      cases b <;> simp [hs, ht]
    · subst i
      obtain ⟨hs, ht⟩ := hm k hk x
      cases b <;> simp [hs, ht]
  · intro u v hne
    obtain ⟨x, b⟩ := u
    obtain ⟨y, c⟩ := v
    by_cases hxy : x = y
    · subst y
      have hbc : b ≠ c := fun h => hne (by rw [h])
      refine ⟨0, by omega, by simp [flip_of_ne hbc], ?_⟩
      intro j hj he
      rcases slots hj with h | ⟨l, hl, h⟩ | ⟨l, hl, h⟩
      · exact h
      · subst j
        exact False.elim ((hm l hl x).2 (by simpa using congrArg Prod.fst he))
      · subst j
        exact False.elim ((hm l hl x).2 (by simpa using congrArg Prod.fst he))
    · obtain ⟨k, hk, hmatch, huniq⟩ := hu x y hxy
      by_cases hbc : b = c
      · subst c
        refine ⟨2*k+2, by omega, by simp [hmatch], ?_⟩
        intro j hj he
        rcases slots hj with h | ⟨l, hl, h⟩ | ⟨l, hl, h⟩
        · subst j
          exact False.elim (hxy (by simpa using congrArg Prod.fst he))
        · subst j
          cases b <;> simp at he
        · subst j
          have hlk := huniq l hl (by simpa using congrArg Prod.fst he)
          rw [hlk]
      · refine ⟨2*k+1, by omega, by simp [hmatch, flip_of_ne hbc], ?_⟩
        intro j hj he
        rcases slots hj with h | ⟨l, hl, h⟩ | ⟨l, hl, h⟩
        · subst j
          exact False.elim (hxy (by simpa using congrArg Prod.fst he))
        · subst j
          have hlk := huniq l hl (by simpa using congrArg Prod.fst he)
          rw [hlk]
        · subst j
          exact False.elim (hbc (by simpa using congrArg Prod.snd he))
  · intro i hi w
    rcases slots hi with h | ⟨k, hk, h⟩ | ⟨k, hk, h⟩
    · subst i
      exact vertical_commutes f _ w
    · subst i
      have hnext : (if 2*k+1+1 = 2*n-1 then 0 else 2*k+1+1) = 2*k+2 := by
        rw [if_neg (show 2*k+1+1 ≠ 2*n-1 by omega)]
      rw [hnext]
      simp only [crossed, uncrossed]
    · subst i
      by_cases hlast : k+1 = n-1
      · rw [if_pos (show 2*k+2+1 = 2*n-1 by omega)]
        exact (vertical_commutes f (2*k+2) w).symm
      · have hnext : (if 2*k+2+1 = 2*n-1 then 0 else 2*k+2+1) = 2*(k+1)+1 := by
          rw [if_neg (show 2*k+2+1 ≠ 2*n-1 by omega)]
          omega
        have hcomm := hc k hk w.1
        rw [if_neg hlast] at hcomm
        rw [hnext]
        simp only [uncrossed, crossed, hcomm]

/- A quadratic finite certificate. The inverse table gives the round for
each ordered pair of distinct vertices. Checking the inverse on both sides
avoids an exhaustive search over witnesses to uniqueness. -/

private def Certificate {n : Nat} (f : Nat → Fin n → Fin n)
    (round : Fin n → Fin n → Nat) : Prop :=
  (∀ i : Fin (n-1), ∀ x : Fin n,
    f i.val (f i.val x) = x ∧ f i.val x ≠ x ∧ round x (f i.val x) = i.val) ∧
  (∀ x y : Fin n, x ≠ y → round x y < n-1 ∧ f (round x y) x = y) ∧
  (∀ i : Fin (n-1), ∀ x : Fin n,
    f i.val (f (if i.val+1 = n-1 then 0 else i.val+1) x) =
    f (if i.val+1 = n-1 then 0 else i.val+1) (f i.val x))

private theorem certificate_good {n : Nat} {f : Nat → Fin n → Fin n}
    {round : Fin n → Fin n → Nat} (h : Certificate f round) : Good n f := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro i hi x
    have hix := h₁ ⟨i,hi⟩ x
    exact ⟨hix.1,hix.2.1⟩
  · intro x y hxy
    obtain ⟨hb, he⟩ := h₂ x y hxy
    refine ⟨round x y, hb, he, ?_⟩
    intro j hj hjx
    subst y
    exact (h₁ ⟨j,hj⟩ x).2.2.symm
  · intro i hi x
    exact h₃ ⟨i,hi⟩ x

private def pick {α : Type} (defaultValue : α) : List α → Nat → α
  | [], _ => defaultValue
  | a :: _, 0 => a
  | _ :: rest, i+1 => pick defaultValue rest i

def f4 (i : Nat) (x : Fin 4) : Fin 4 :=
  pick (0 : Fin 4) (match i with
    | 0 => [1, 0, 3, 2]
    | 1 => [2, 3, 0, 1]
    | 2 => [3, 2, 1, 0]
    | _ => []) x.val

private def index4 (x y : Fin 4) : Nat :=
  pick (0 : Nat) (match x.val with
    | 0 => [0, 0, 1, 2]
    | 1 => [0, 0, 2, 1]
    | 2 => [1, 2, 0, 0]
    | 3 => [2, 1, 0, 0]
    | _ => []) y.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem good4 : Good 4 f4 := by
  apply certificate_good (round := index4)
  unfold Certificate
  decide

/-- Dinitz, Dukes and Stinson (2005), Figure 1, in partner notation. -/
def f12 (i : Nat) (x : Fin 12) : Fin 12 :=
  pick (0 : Fin 12) (match i with
    | 0 => [1, 0, 6, 4, 3, 11, 2, 9, 10, 7, 8, 5]
    | 1 => [2, 6, 0, 9, 7, 10, 1, 4, 11, 3, 5, 8]
    | 2 => [3, 4, 9, 0, 1, 8, 7, 6, 5, 2, 11, 10]
    | 3 => [4, 3, 8, 1, 0, 9, 11, 10, 2, 5, 7, 6]
    | 4 => [5, 2, 1, 8, 9, 0, 10, 11, 3, 4, 6, 7]
    | 5 => [8, 7, 11, 5, 6, 3, 4, 1, 0, 10, 9, 2]
    | 6 => [6, 5, 10, 7, 8, 1, 0, 3, 4, 11, 2, 9]
    | 7 => [7, 10, 5, 6, 11, 2, 3, 0, 9, 8, 1, 4]
    | 8 => [9, 11, 3, 2, 10, 6, 5, 8, 7, 0, 4, 1]
    | 9 => [11, 9, 4, 10, 2, 7, 8, 5, 6, 1, 3, 0]
    | 10 => [10, 8, 7, 11, 5, 4, 9, 2, 1, 6, 0, 3]
    | _ => []) x.val

private def index12 (x y : Fin 12) : Nat :=
  pick (0 : Nat) (match x.val with
    | 0 => [0, 0, 1, 2, 3, 4, 6, 7, 5, 8, 10, 9]
    | 1 => [0, 0, 4, 3, 2, 6, 1, 5, 10, 9, 7, 8]
    | 2 => [1, 4, 0, 8, 9, 7, 0, 10, 3, 2, 6, 5]
    | 3 => [2, 3, 8, 0, 0, 5, 7, 6, 4, 1, 9, 10]
    | 4 => [3, 2, 9, 0, 0, 10, 5, 1, 6, 4, 8, 7]
    | 5 => [4, 6, 7, 5, 10, 0, 8, 9, 2, 3, 1, 0]
    | 6 => [6, 1, 0, 7, 5, 8, 0, 2, 9, 10, 4, 3]
    | 7 => [7, 5, 10, 6, 1, 9, 2, 0, 8, 0, 3, 4]
    | 8 => [5, 10, 3, 4, 6, 2, 9, 8, 0, 7, 0, 1]
    | 9 => [8, 9, 2, 1, 4, 3, 10, 0, 7, 0, 5, 6]
    | 10 => [10, 7, 6, 9, 8, 1, 4, 3, 0, 5, 0, 2]
    | 11 => [9, 8, 5, 10, 7, 0, 3, 4, 1, 6, 2, 0]
    | _ => []) y.val

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem good12 : Good 12 f12 := by
  apply certificate_good (round := index12)
  unfold Certificate
  decide

end Doubling


/-!
Transport of partner maps and the reduction to odd m at least five.
-/

namespace Conclusion

open Doubling

/-- A bijection on vertices preserves all three assertions in Good. -/
theorem relabel {V W : Type} {n : Nat} {f : Nat → V → V}
    (hf : Good n f) (encode : W → V) (decode : V → W)
    (left : ∀ x, decode (encode x) = x)
    (right : ∀ y, encode (decode y) = y) :
    Good n (fun i x => decode (f i (encode x))) := by
  obtain ⟨pair, unique, comm⟩ := hf
  refine ⟨?_, ?_, ?_⟩
  · intro i hi x
    constructor
    · change decode (f i (encode (decode (f i (encode x))))) = x
      rw [right, (pair i hi (encode x)).1, left]
    · intro he
      apply (pair i hi (encode x)).2
      have he' := congrArg encode he
      exact (right _).symm.trans he'
  · intro x y hxy
    have hne : encode x ≠ encode y := by
      intro he
      apply hxy
      exact (left x).symm.trans ((congrArg decode he).trans (left y))
    obtain ⟨i, hi, he, onlyRound⟩ := unique (encode x) (encode y) hne
    refine ⟨i, hi, (congrArg decode he).trans (left y), ?_⟩
    intro j hj hjx
    exact onlyRound j hj ((right _).symm.trans (congrArg encode hjx))
  · intro i hi x
    simp only [right, comm i hi]

private def split {n : Nat} (x : Fin (2*n)) : Fin n × Bool :=
  (⟨x.val/2, by omega⟩, if x.val % 2 = 0 then false else true)

private def join {n : Nat} (v : Fin n × Bool) : Fin (2*n) :=
  ⟨2*v.1.val + (if v.2 then 1 else 0), by
    have := v.1.isLt
    split <;> omega⟩

private theorem join_split {n : Nat} (x : Fin (2*n)) : join (split x) = x := by
  apply Fin.ext
  by_cases h : x.val % 2 = 0 <;> simp [join, split, h] <;> omega

private theorem split_join {n : Nat} (v : Fin n × Bool) : split (join v) = v := by
  obtain ⟨x,b⟩ := v
  cases b <;> apply Prod.ext
  · apply Fin.ext
    simp [split, join] <;> omega
  · simp [split, join] <;> omega
  · apply Fin.ext
    simp [split, join] <;> omega
  · simp [split, join] <;> omega

private theorem compress {n k : Nat} {f : Nat → Fin n × Bool → Fin n × Bool}
    (hf : Good k f) : ∃ g : Nat → Fin (2*n) → Fin (2*n), Good k g :=
  ⟨_, relabel hf split join join_split split_join⟩

private theorem compressTwice {m : Nat}
    {f : Nat → (Bool × Bool × Fin m) → (Bool × Bool × Fin m)}
    (hf : Good (4*m) f) : ∃ g : Nat → Fin (4*m) → Fin (4*m), Good (4*m) g := by
  let enc : Fin (2*m) × Bool → Bool × Bool × Fin m :=
    fun v => (v.2, (split v.1).2, (split v.1).1)
  let dec : Bool × Bool × Fin m → Fin (2*m) × Bool :=
    fun v => (join (v.2.2,v.2.1), v.1)
  have hl : ∀ v, dec (enc v) = v := by
    intro v
    change (join (split v.1), v.2) = v
    rw [join_split]
  have hr : ∀ v, enc (dec v) = v := by
    intro v
    simp [enc, dec, split_join]
  have cert := compress (relabel hf enc dec hl hr)
  rw [show 2*(2*m) = 4*m by omega] at cert
  exact cert

/-- The odd-order core, the two certificates and doubling suffice for every
positive multiple of four. The core hypothesis is explicit. -/
theorem sufficiency
    (oddBase : ∀ m : Nat, 5 ≤ m → m%2=1 →
      ∃ f : Nat → (Bool × Bool × Fin m) → (Bool × Bool × Fin m), Good (4*m) f) :
    ∀ m : Nat, 0 < m → ∃ f : Nat → Fin (4*m) → Fin (4*m), Good (4*m) f := by
  intro m
  induction m using Nat.strongRecOn
  rename_i m ih
  intro hm
  by_cases even : m % 2 = 0
  · obtain ⟨f,hf⟩ := ih (m/2) (by omega) (by omega)
    have cert := compress (good_double (by omega) hf)
    rw [show 2*(4*(m/2)) = 4*m by omega] at cert
    exact cert
  · by_cases small : m < 5
    · have casesSmall : m = 1 ∨ m = 3 := by omega
      rcases casesSmall with h | h
      · subst m
        exact ⟨f4, good4⟩
      · subst m
        exact ⟨f12, good12⟩
    · obtain ⟨f,hf⟩ := oddBase m (by omega) (by omega)
      exact compressTwice hf

end Conclusion


/-!
Necessity of divisibility by four. The two first rounds decompose the
vertices into orbits of four. We count by removing one whole orbit at a time.
-/

namespace Necessity

private theorem enumerate {n : Nat} (k : Nat) (hk : k ≤ n) :
    ∃ l : List (Fin n), l.Nodup ∧ l.length = k ∧
      ∀ x : Fin n, x ∈ l ↔ x.val < k := by
  induction k with
  | zero => exact ⟨[], by simp, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨l, nd, len, mem⟩ := ih (by omega)
    let v : Fin n := ⟨k, hk⟩
    refine ⟨v :: l, ?_, by simp [len], ?_⟩
    · apply List.nodup_cons.mpr
      exact ⟨fun h => (Nat.lt_irrefl k) ((mem v).mp h), nd⟩
    · intro x
      rw [List.mem_cons, mem]
      have eqv : x = v ↔ x.val = k :=
        ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
      rw [eqv]
      omega

private theorem takeOut {V : Type} (a : V) (l : List V)
    (nd : l.Nodup) (ha : a ∈ l) :
    ∃ r : List V, r.Nodup ∧ r.length+1 = l.length ∧
      ∀ x, x ∈ r ↔ x ∈ l ∧ x ≠ a := by
  induction l with
  | nil => simp at ha
  | cons v l ih =>
    obtain ⟨hv,nd'⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with h | h
    · subst a
      refine ⟨l, nd', rfl, ?_⟩
      intro x
      rw [List.mem_cons]
      constructor
      · intro hx
        exact ⟨Or.inr hx, fun he => hv (he ▸ hx)⟩
      · rintro ⟨he | hx, hne⟩
        · exact False.elim (hne he)
        · exact hx
    · obtain ⟨r, nr, len, mem⟩ := ih nd' h
      refine ⟨v :: r, List.nodup_cons.mpr ⟨fun hv' => hv ((mem v).mp hv').1, nr⟩,
        by simp [len], ?_⟩
      intro x
      rw [List.mem_cons, List.mem_cons, mem]
      constructor
      · rintro (hx | ⟨hx,hn⟩)
        · subst x
          exact ⟨Or.inl rfl, fun he => hv (he.symm ▸ h)⟩
        · exact ⟨Or.inr hx, hn⟩
      · rintro ⟨hx | hx, hn⟩
        · exact Or.inl hx
        · exact Or.inr ⟨hx,hn⟩

private theorem orbitCount {V : Type} (a b : V → V)
    (aa : ∀ x, a (a x) = x) (bb : ∀ x, b (b x) = x)
    (ab : ∀ x, a (b x) = b (a x))
    (an : ∀ x, a x ≠ x) (bn : ∀ x, b x ≠ x)
    (diff : ∀ x, b x ≠ a x) :
    ∀ k : Nat, ∀ l : List V, l.length = k → l.Nodup →
      (∀ x, x ∈ l → a x ∈ l ∧ b x ∈ l) → k % 4 = 0 := by
  intro k
  induction k using Nat.strongRecOn
  rename_i k ih
  intro l len nd closed
  cases l with
  | nil => subst k; rfl
  | cons x tail =>
    have hx : x ∈ x :: tail := List.mem_cons.mpr (Or.inl rfl)
    obtain ⟨ha, hb⟩ := closed x hx
    have hab := (closed (b x) hb).1
    have h0 : a (b x) ≠ x := by
      intro he
      exact diff x ((aa (b x)).symm.trans (congrArg a he))
    have h1 : a (b x) ≠ a x := by
      intro he
      exact bn x ((aa (b x)).symm.trans ((congrArg a he).trans (aa x)))
    obtain ⟨l1,n1,e1,m1⟩ := takeOut x _ nd hx
    obtain ⟨l2,n2,e2,m2⟩ := takeOut (a x) l1 n1 ((m1 _).mpr ⟨ha,an x⟩)
    obtain ⟨l3,n3,e3,m3⟩ := takeOut (b x) l2 n2
      ((m2 _).mpr ⟨(m1 _).mpr ⟨hb,bn x⟩,diff x⟩)
    obtain ⟨r,n4,e4,m4⟩ := takeOut (a (b x)) l3 n3
      ((m3 _).mpr ⟨(m2 _).mpr ⟨(m1 _).mpr ⟨hab,h0⟩,h1⟩,an (b x)⟩)
    have mem : ∀ y, y ∈ r ↔ y ∈ x :: tail ∧ y ≠ x ∧ y ≠ a x ∧
        y ≠ b x ∧ y ≠ a (b x) := by
      intro y
      rw [m4,m3,m2,m1]
      simp only [and_assoc]
    have remain : ∀ y, y ∈ r → a y ∈ r ∧ b y ∈ r := by
      intro y hy
      obtain ⟨h,hn,ha',hb',hab'⟩ := (mem y).mp hy
      obtain ⟨hay,hby⟩ := closed y h
      constructor
      · apply (mem _).mpr
        refine ⟨hay, ?_, ?_, ?_, ?_⟩
        · intro he
          exact ha' ((aa y).symm.trans (congrArg a he))
        · intro he
          exact hn ((aa y).symm.trans ((congrArg a he).trans (aa x)))
        · intro he
          exact hab' ((aa y).symm.trans (congrArg a he))
        · intro he
          exact hb' ((aa y).symm.trans ((congrArg a he).trans (aa (b x))))
      · apply (mem _).mpr
        refine ⟨hby, ?_, ?_, ?_, ?_⟩
        · intro he
          exact hb' ((bb y).symm.trans (congrArg b he))
        · intro he
          exact hab' ((bb y).symm.trans ((congrArg b he).trans (ab x).symm))
        · intro he
          exact hn ((bb y).symm.trans ((congrArg b he).trans (bb x)))
        · intro he
          exact ha' ((bb y).symm.trans ((congrArg b (he.trans (ab x))).trans (bb (a x))))
    have less : r.length < k := by omega
    have div := ih r.length less r rfl n4 remain
    omega

/-- A commuting pair of disjoint, fixed-point-free partner maps forces
the order of a complete round robin to be divisible by four. -/
theorem necessity {n : Nat} (hn : 4 ≤ n) {f : Nat → Fin n → Fin n}
    (hf : Doubling.Good n f) : 4 ∣ n := by
  obtain ⟨pair, unique, comm⟩ := hf
  have h0 : 0 < n-1 := by omega
  have h1 : 1 < n-1 := by omega
  have c : ∀ x, f 0 (f 1 x) = f 1 (f 0 x) := by
    intro x
    have hc := comm 0 h0 x
    rw [if_neg (show 0+1 ≠ n-1 by omega)] at hc
    exact hc
  have diff : ∀ x, f 1 x ≠ f 0 x := by
    intro x he
    obtain ⟨i,_,_,hi⟩ := unique x (f 0 x) (Ne.symm (pair 0 h0 x).2)
    have p := hi 0 h0 rfl
    have q := hi 1 h1 he
    omega
  obtain ⟨l,nd,len,mem⟩ := enumerate (n := n) n (Nat.le_refl n)
  have full : ∀ x, x ∈ l := fun x => (mem x).mpr x.isLt
  have h := orbitCount (f 0) (f 1) (fun x => (pair 0 h0 x).1)
    (fun x => (pair 1 h1 x).1) c (fun x => (pair 0 h0 x).2)
    (fun x => (pair 1 h1 x).2) diff n l len nd (fun _ _ => ⟨full _, full _⟩)
  exact Nat.dvd_of_mod_eq_zero h

end Necessity


/-!
The exceptional odd orders m = 6*k+3, k >= 1.

Write X(x) for D_{-x/2}, Y(y) for E_{y/2}.  These are *scaled*
coordinates, so a gap P(s,r) requires x = r-s and y = r+s modulo m.
We keep signed integer representatives to avoid division in a finite ring.

Each cell contributes X, middle, Y, trailing in that order.  One empty
trailing gap is deleted.  A gap h(j) means H_{j/2} in both halves, p(s,r)
means P_s in the first half and P_r in the other.  The code of a P factor
is in [0,m), an H factor in [m,2*m-1), and the empty gap has code 2*m-1.
The main statement is 'exceptional_ordering' below.
-/

namespace FourCycles.Ordering

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

def m (k : Int) : Int := 6*k+3

inductive Cell where
  | firstA
  | mainA (i : Int)
  | extraA (i : Int)
  | firstB
  | mainB (i : Int)
  | extraB (i : Int)
  | last

inductive Gap where
  | empty
  | h (j : Int)
  | p (s r : Int)

def valid (k : Int) : Cell → Prop
  | .firstA => True
  | .mainA i => 1 ≤ i ∧ i ≤ 2*k+1
  | .extraA i => 1 ≤ i ∧ i < k
  | .firstB => True
  | .mainB i => 1 ≤ i ∧ i ≤ 2*k+1
  | .extraB i => 1 ≤ i ∧ i < k
  | .last => True

def primary (k i : Int) : Int := if i < k then 2*i-1 else i+k-1

def rank (k : Int) : Cell → Int
  | .firstA => 0
  | .mainA i => primary k i
  | .extraA i => 2*i
  | .firstB => 3*k+1
  | .mainB i => 3*k+1 + primary k i
  | .extraB i => 3*k+1 + 2*i
  | .last => 6*k+2

def nextCell (k : Int) : Cell → Cell
  | .firstA => .mainA 1
  | .mainA i => if i < k then .extraA i else
                if i = 2*k+1 then .firstB else .mainA (i+1)
  | .extraA i => .mainA (i+1)
  | .firstB => .mainB 1
  | .mainB i => if i < k then .extraB i else
                if i = 2*k+1 then .last else .mainB (i+1)
  | .extraB i => .mainB (i+1)
  | .last => .firstA

def x (k : Int) : Cell → Int
  | .firstA => 3*k+3
  | .mainA i => i+2
  | .extraA i => (i+2*k+1)+2
  | .firstB => 2-3*k
  | .mainB i => 3-i
  | .extraB i => 3-(i+2*k+1)
  | .last => 1-3*k

def y (k : Int) : Cell → Int
  | .firstA => 3
  | .mainA i => 3*i+2
  | .extraA i => 3*i+3
  | .firstB => 0
  | .mainB i => 1-3*i
  | .extraB i => 3*k+3+3*i
  | .last => 3*k+3

def middle (k : Int) : Cell → Gap
  | .firstA => .h 1
  | .mainA i => .p i (2*i+2)
  | .extraA i => .h (2*i)
  | .firstB => .h (3*k+2)
  | .mainB i => .p (-1-i) (2-2*i)
  | .extraB i => .h (3*k+1+2*i)
  | .last => .p (3*k+1) 2

def trailing (k : Int) : Cell → Gap
  | .firstA => .p 0 3
  | .mainA i => if i < k then .p (i+2*k+1) (2*(i+2*k+1)+2)
                else .h (k+i)
  | .extraA i => .h (2*i+1)
  | .firstB => .p (-1) 1
  | .mainB i => if i < k then .p (-1-(i+2*k+1)) (2-2*(i+2*k+1))
                else .h (3*k+1+k+i)
  | .extraB i => .h (3*k+1+2*i+1)
  | .last => .empty

/-- One step of reduction suffices for the representatives used here. -/
def wrap (N a : Int) : Int :=
  if a < 0 then a+N else if N ≤ a then a-N else a

def same (N a b : Int) : Prop := a = b ∨ a = b+N ∨ a = b-N

def fits (k u v : Int) : Gap → Prop
  | .empty => True
  | .h j => 1 ≤ j ∧ j < m k
  | .p s r => u = r-s ∧ same (m k) v (r+s)

def advance (k j : Int) : Int := if j+1 = m k then 0 else j+1

theorem successor (k : Int) (hk : 1 ≤ k) (c : Cell) (hc : valid k c) :
    valid k (nextCell k c) ∧
    rank k (nextCell k c) = advance k (rank k c) := by
  have hnk : ¬ (2*k+1 < k) := by omega
  cases c with
  | mainA i =>
    by_cases h : i < k <;> by_cases e : i = 2*k+1 <;>
      simp [valid,nextCell,rank,advance,m,primary,h,e,hnk] at hc ⊢ <;>
      (repeat' split) <;> omega
  | mainB i =>
    by_cases h : i < k <;> by_cases e : i = 2*k+1 <;>
      simp [valid,nextCell,rank,advance,m,primary,h,e,hnk] at hc ⊢ <;>
      (repeat' split) <;> omega
  | _ =>
    simp [valid,nextCell,rank,advance,m,primary] at hc ⊢ <;>
      (repeat' split) <;> omega

theorem gap_fits (k : Int) (hk : 1 ≤ k) (c : Cell) (hc : valid k c) :
    fits k (x k c) (y k c) (middle k c) ∧
    fits k (x k (nextCell k c)) (y k c) (trailing k c) ∧
    middle k c ≠ .empty ∧ (trailing k c = .empty ↔ c = .last) := by
  have hnk : ¬ (2*k+1 < k) := by omega
  cases c with
  | mainA i =>
    by_cases h : i < k <;> by_cases e : i = 2*k+1 <;>
      simp [valid,x,y,middle,trailing,nextCell,fits,same,m,h,e,hnk] at hc ⊢ <;> omega
  | mainB i =>
    by_cases h : i < k <;> by_cases e : i = 2*k+1 <;>
      simp [valid,x,y,middle,trailing,nextCell,fits,same,m,h,e,hnk] at hc ⊢ <;> omega
  | _ => simp [valid,x,y,middle,trailing,nextCell,fits,same,m] at hc ⊢ <;> omega

/-! Elementary finite counting, over integer intervals. -/

def Inside (N i : Int) : Prop := 0 ≤ i ∧ i < N

structure Complete {α : Type} (ok : α → Prop) (N : Int) (f : α → Int) : Prop where
  bounded : ∀ a, ok a → Inside N (f a)
  unique : ∀ a b, ok a → ok b → f a = f b → a = b
  covers : ∀ y, Inside N y → ∃ a, ok a ∧ f a = y

/-- An injection of an integer interval into itself is onto.
Delete the last argument, replacing a last value by its image. -/
private theorem ontoNat (n : Nat) (f : Int → Int)
    (bd : ∀ i, Inside n i → Inside n (f i))
    (inj : ∀ i j, Inside n i → Inside n j → f i = f j → i = j) :
    ∀ y, Inside n y → ∃ i, Inside n i ∧ f i = y := by
  induction n generalizing f with
  | zero =>
    intro y hy
    unfold Inside at hy
    omega
  | succ n ih =>
    let g : Int → Int := fun i => if f i = n then f n else f i
    have lift (i : Int) (hi : Inside n i) : Inside (n+1 : Nat) i := by
      unfold Inside at *
      omega
    have hn : Inside (n+1 : Nat) n := by unfold Inside; omega
    have ne (i : Int) (hi : Inside n i) : f i ≠ f n := by
      intro e
      have h := inj i n (lift i hi) hn e
      unfold Inside at hi
      omega
    have gb (i : Int) (hi : Inside n i) : Inside n (g i) := by
      have hi' := bd i (lift i hi)
      have hn' := bd n hn
      have hne := ne i hi
      unfold Inside at hi' hn' ⊢
      dsimp [g]
      split <;> omega
    have gi (i j : Int) (hi : Inside n i) (hj : Inside n j)
        (he : g i = g j) : i = j := by
      have ni := ne i hi
      have nj := ne j hj
      apply inj i j (lift i hi) (lift j hj)
      dsimp [g] at he
      split at he <;> split at he <;> omega
    intro y hy
    by_cases ey : y = f n
    · exact ⟨n, hn, ey.symm⟩
    by_cases en : y = n
    · have sm : Inside n (f n) := by
        have hb := bd n hn
        unfold Inside at hb ⊢
        omega
      obtain ⟨i, hi, eq⟩ := ih g gb gi (f n) sm
      have ni := ne i hi
      refine ⟨i, lift i hi, ?_⟩
      dsimp [g] at eq
      split at eq <;> omega
    · have sm : Inside n y := by unfold Inside at hy ⊢; omega
      obtain ⟨i, hi, eq⟩ := ih g gb gi y sm
      refine ⟨i, lift i hi, ?_⟩
      dsimp [g] at eq
      split at eq <;> omega

private theorem reindex {α : Type} {ok : α → Prop} {N : Int}
    {ranker : α → Int} (t : Complete ok N ranker)
    (f : α → Int)
    (bd : ∀ i, ok i → Inside N (f i))
    (inj : ∀ i j, ok i → ok j → f i = f j → i = j) :
    Complete ok N f := by
  refine ⟨bd,inj,?_⟩
  intro y hy
  have hn : (N.toNat : Int) = N := by unfold Inside at hy; omega
  let pick := fun (i : Int) (hi : Inside N i) => Classical.choose (t.covers i hi)
  have hp (i : Int) (hi : Inside N i) :
      ok (pick i hi) ∧ ranker (pick i hi) = i :=
    Classical.choose_spec (t.covers i hi)
  haveI : DecidablePred (Inside N) := fun i =>
    inferInstanceAs (Decidable (0 ≤ i ∧ i < N))
  let g : Int → Int := fun i => if hi : Inside N i then f (pick i hi) else 0
  have gb (i : Int) (hi : Inside N i) : Inside N (g i) := by
    dsimp [g]
    rw [dif_pos hi]
    exact bd _ (hp i hi).1
  have gi (i j : Int) (hi : Inside N i) (hj : Inside N j)
      (he : g i = g j) : i = j := by
    dsimp [g] at he
    rw [dif_pos hi, dif_pos hj] at he
    have e := inj _ _ (hp i hi).1 (hp j hj).1 he
    exact (hp i hi).2.symm.trans ((congrArg ranker e).trans (hp j hj).2)
  have onto := ontoNat N.toNat g
  rw [hn] at onto
  obtain ⟨i,hi,eq⟩ := onto gb gi y hy
  dsimp [g] at eq
  rw [dif_pos hi] at eq
  exact ⟨pick i hi,(hp i hi).1,eq⟩

/-! Ranks, then the two lists of cross factors. -/

private theorem half_positions (k j : Int) (_hk : 1 ≤ k)
    (hj : 0 ≤ j ∧ j ≤ 3*k) :
    j = 0 ∨ (∃ i, (1 ≤ i ∧ i ≤ 2*k+1) ∧ primary k i = j) ∨
    (∃ i, (1 ≤ i ∧ i < k) ∧ 2*i = j) := by
  by_cases e : j = 0
  · exact Or.inl e
  right
  by_cases lo : j < 2*k-1
  · by_cases ev : j % 2 = 0
    · right
      exact ⟨j/2, by omega⟩
    · left
      refine ⟨(j+1)/2, by omega, ?_⟩
      unfold primary
      split <;> omega
  · left
    refine ⟨j-k+1, by omega, ?_⟩
    unfold primary
    split <;> omega

theorem chronology (k : Int) (hk : 1 ≤ k) :
    Complete (valid k) (m k) (rank k) := by
  constructor
  · intro a ha
    cases a <;> simp [Inside, valid, rank, m, primary] at *
    all_goals (repeat' split) <;> omega
  · intro a b ha hb he
    cases a <;> cases b <;> simp [valid, rank, primary] at *
    all_goals (repeat' split at he) <;> omega
  · intro j hj
    unfold Inside m at hj
    by_cases low : j ≤ 3*k
    · rcases half_positions k j hk (by omega) with e | ⟨i,hi,eq⟩ | ⟨i,hi,eq⟩
      · exact ⟨.firstA, trivial, e.symm⟩
      · exact ⟨.mainA i, hi, eq⟩
      · exact ⟨.extraA i, hi, eq⟩
    by_cases en : j = 6*k+2
    · exact ⟨.last, trivial, en.symm⟩
    rcases half_positions k (j-(3*k+1)) hk (by omega) with e | ⟨i,hi,eq⟩ | ⟨i,hi,eq⟩
    · exact ⟨.firstB, trivial, by simp only [rank]; omega⟩
    · exact ⟨.mainB i, hi, by simp only [rank]; omega⟩
    · exact ⟨.extraB i, hi, by simp only [rank]; omega⟩

/-- X labels run from 1-3k through 3k+3.  Shift this interval to start at 0. -/
def xCode (k : Int) (c : Cell) : Int := x k c + 3*k - 1

def yCode (k : Int) (c : Cell) : Int := wrap (m k) (y k c)

theorem x_coverage (k : Int) (hk : 1 ≤ k) :
    Complete (valid k) (m k) (xCode k) := by
  apply reindex (chronology k hk)
  · intro a ha
    cases a <;> simp [Inside, valid, xCode, x, m] at * <;> omega
  · intro a b ha hb he
    cases a <;> cases b <;> simp [valid, xCode, x] at * <;> omega

private theorem wrap_eq (n i j : Int) (he : wrap n i = wrap n j) :
    i = j ∨ i = j+n ∨ i = j-n ∨ i = j+2*n ∨ i = j-2*n := by
  unfold wrap at he
  (repeat' split at he) <;> omega

theorem y_coverage (k : Int) (hk : 1 ≤ k) :
    Complete (valid k) (m k) (yCode k) := by
  apply reindex (chronology k hk)
  · intro a ha
    cases a <;> simp [Inside, valid, yCode, y, m, wrap] at *
    all_goals (repeat' split) <;> omega
  · intro a b ha hb he
    have d := wrap_eq (m k) (y k a) (y k b) he
    clear he
    cases a <;> cases b <;> simp [valid, y, m] at * <;> omega

/-! Two positions per cell, false for the middle and true for the trailing gap. -/

abbrev Slot := Cell × Bool

def available (k : Int) (a : Slot) : Prop := valid k a.1

def position (k : Int) (a : Slot) : Int :=
  2*rank k a.1 + if a.2 then 1 else 0

def gap (k : Int) (a : Slot) : Gap :=
  if a.2 then trailing k a.1 else middle k a.1

theorem positions (k : Int) (hk : 1 ≤ k) :
    Complete (available k) (2*m k) (position k) := by
  have t := chronology k hk
  constructor
  · intro a ha
    have h := t.bounded a.1 ha
    unfold Inside at h ⊢
    unfold position
    split <;> omega
  · rintro ⟨a,u⟩ ⟨b,v⟩ ha hb he
    have eq : rank k a = rank k b := by
      cases u <;> cases v <;> simp [position] at he <;> omega
    have e := t.unique a b ha hb eq
    subst b
    cases u <;> cases v <;> simp [position] at * <;> omega
  · intro j hj
    unfold Inside at hj
    have hj' : Inside (m k) (j/2) := by unfold Inside; omega
    obtain ⟨c,hc,hj2⟩ := t.covers _ hj'
    by_cases ev : j%2 = 0
    · exact ⟨(c,false), hc, by simp [position]; omega⟩
    · exact ⟨(c,true), hc, by simp [position]; omega⟩

/-! Recovering a gap's position from either half's internal factor.
The two groups each have 3k+1 blocks.  Locally the P factors indexed by
t > 2k+1 come after a Y, at the second occurrence of its residue. -/

def localP (k t : Int) : Int :=
  if t = 0 then 1
  else if t < k then 4*t-2
  else if t ≤ 2*k+1 then 2*(t+k-1)
  else 4*(t-(2*k+1))-1

def localH (k j : Int) : Int :=
  if j = 1 then 0
  else if j < 2*k then 2*j-j%2
  else 2*j-1

def pPos (k s : Int) : Int :=
  if s = 3*k+1 then 2*(m k-1)
  else if 0 ≤ s then localP k s else 2*(3*k+1) + localP k (-1-s)

def hPos (k j : Int) : Int :=
  if j ≤ 3*k+1 then localH k j else 2*(3*k+1) + localH k (j-(3*k+1))

/-- Signed representatives of the pairs of the ordinary queens permutation. -/
def diagonal (k s r : Int) : Prop :=
  (s = 0 ∧ r = 3) ∨
  (s = -1 ∧ r = 1) ∨
  (s = 3*k+1 ∧ r = 2) ∨
  (1 ≤ s ∧ s ≤ 3*k ∧ r = 2*s+2) ∨
  (-3*k-1 ≤ s ∧ s ≤ -2 ∧ r = 2*s+4)

def located (k t : Int) : Gap → Prop
  | .empty => t = 2*m k-1
  | .h j => 1 ≤ j ∧ j < m k ∧ t = hPos k j
  | .p s r => diagonal k s r ∧ t = pPos k s

theorem location (k : Int) (hk : 1 ≤ k) (a : Slot) (ha : available k a) :
    located k (position k a) (gap k a) := by
  rcases a with ⟨c,t⟩
  cases c with
  | mainA i =>
    by_cases e : i < k <;> cases t <;>
      simp [available, valid, position, gap, middle, trailing, rank, primary, e,
            located, diagonal, hPos, pPos, localH, localP, m] at ha ⊢ <;>
      (repeat' split) <;> omega
  | mainB i =>
    by_cases e : i < k <;> cases t <;>
      simp [available, valid, position, gap, middle, trailing, rank, primary, e,
            located, diagonal, hPos, pPos, localH, localP, m] at ha ⊢ <;>
      (repeat' split) <;> omega
  | _ =>
    cases t <;>
      simp [available, valid, position, gap, middle, trailing, rank,
            located, diagonal, hPos, pPos, localH, localP, m] at ha ⊢ <;>
      (repeat' split) <;> omega

/-- In the first half shift [-3k-1,3k+1] to [0,m). In the second
half reduce the signed representative r to [0,m). -/
def pCode (k : Int) (right : Bool) (s r : Int) : Int :=
  if right then wrap (m k) r else s+3*k+1

def code (k : Int) (right : Bool) : Gap → Int
  | .empty => 2*m k-1
  | .h j => m k-1+j
  | .p s r => pCode k right s r

private theorem p_bounds (k : Int) (hk : 1 ≤ k) (right : Bool)
    (s r : Int) (h : diagonal k s r) : Inside (m k) (pCode k right s r) := by
  unfold diagonal at h
  unfold Inside pCode wrap m
  (repeat' split) <;> omega

private theorem p_unique (k : Int) (_hk : 1 ≤ k) (right : Bool)
    (s r s' r' : Int) (h : diagonal k s r) (h' : diagonal k s' r')
    (eq : pCode k right s r = pCode k right s' r') : s = s' := by
  cases right with
  | false => simp [pCode] at eq; omega
  | true =>
    have he : wrap (m k) r = wrap (m k) r' := eq
    have hw := wrap_eq (m k) r r' he
    unfold diagonal at h h'
    unfold m at hw
    omega

private theorem code_bounds (k : Int) (hk : 1 ≤ k) (right : Bool)
    (t : Int) (a : Gap) (ha : located k t a) :
    Inside (2*m k) (code k right a) := by
  cases a with
  | empty => unfold Inside; simp only [code, m]; omega
  | h j => simp only [located, m] at ha; simp only [Inside, code, m]; omega
  | p s r =>
    have hb := p_bounds k hk right s r ha.1
    simp only [Inside, code] at hb ⊢
    omega

private theorem code_position (k : Int) (hk : 1 ≤ k) (right : Bool)
    (i j : Int) (a b : Gap) (ha : located k i a) (hb : located k j b)
    (eq : code k right a = code k right b) : i = j := by
  cases a with
  | empty =>
    cases b with
    | empty => simp only [located] at ha hb; omega
    | h v => simp only [located, code] at ha hb eq; omega
    | p s r =>
      have h := p_bounds k hk right s r hb.1
      simp only [Inside, code] at h eq
      omega
  | h u =>
    cases b with
    | empty => simp only [located, code] at ha hb eq; omega
    | h v =>
      simp only [code] at eq
      have e : u = v := by omega
      subst v
      exact ha.2.2.trans hb.2.2.symm
    | p s r =>
      have h := p_bounds k hk right s r hb.1
      simp only [Inside, located, code] at h ha eq
      omega
  | p s r =>
    have h := p_bounds k hk right s r ha.1
    cases b with
    | empty => simp only [Inside, code] at h eq; omega
    | h v => simp only [Inside, located, code] at h hb eq; omega
    | p u v =>
      have e := p_unique k hk right s r u v ha.1 hb.1 eq
      subst u
      exact ha.2.trans hb.2.symm

theorem internal_coverage (k : Int) (hk : 1 ≤ k) (right : Bool) :
    Complete (available k) (2*m k) (fun a => code k right (gap k a)) := by
  apply reindex (positions k hk)
  · intro a ha
    exact code_bounds k hk right _ _ (location k hk a ha)
  · intro a b ha hb eq
    apply (positions k hk).unique a b ha hb
    exact code_position k hk right _ _ _ _ (location k hk a ha) (location k hk b hb) eq

/-! These statements use integer representatives, rather than a library for
residue classes. They record the connection of the codes to the original
scaled labels. The X and first P lists use shifted consecutive intervals. -/

theorem represented (k : Int) (c : Cell) :
    x k c = xCode k c + (1-3*k) ∧ same (m k) (y k c) (yCode k c) := by
  unfold xCode yCode same wrap
  (repeat' split) <;> omega

theorem p_represented (k s r : Int) :
    s = pCode k false s r - (3*k+1) ∧ same (m k) r (pCode k true s r) := by
  simp [pCode, same, wrap]
  (repeat' split) <;> omega

/-- For m=6k+3, the cells occupy all m consecutive positions uniquely.
Each X and Y occurs exactly once. In each half the 2m gap slots contain
all m labels P, all m-1 labels H and one empty slot, exactly once each.
For both incident gaps the required signed arithmetic is verified, including
the return to the first cell. This is the ordering step, separate from the
interpretation of factors as matchings of the underlying complete graph. -/
theorem exceptional_ordering (k : Int) (hk : 1 ≤ k) :
    Complete (valid k) (m k) (rank k) ∧
    Complete (valid k) (m k) (xCode k) ∧
    Complete (valid k) (m k) (yCode k) ∧
    (∀ right : Bool, Complete (available k) (2*m k)
      (fun a => code k right (gap k a))) ∧
    (∀ c, valid k c →
      valid k (nextCell k c) ∧
      rank k (nextCell k c) = advance k (rank k c) ∧
      fits k (x k c) (y k c) (middle k c) ∧
      fits k (x k (nextCell k c)) (y k c) (trailing k c) ∧
      middle k c ≠ .empty ∧ (trailing k c = .empty ↔ c = .last)) := by
  refine ⟨chronology k hk, x_coverage k hk, y_coverage k hk,
    internal_coverage k hk, ?_⟩
  intro c hc
  have s := successor k hk c hc
  exact ⟨s.1, s.2, gap_fits k hk c hc⟩

end FourCycles.Ordering



/-! Assembly of cyclic schedules from a plan and a family of factors.
This file uses Doubling.Good and FourCycles.Ordering.{Inside, Complete}. -/
namespace FourCycles.Assembly
open FourCycles.Ordering

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

def Fits (N x y l r : Int) : Prop :=
  (l = r ∧ N ≤ l) ∨ (Inside N l ∧ Inside N r ∧ x = (r-l)%N ∧ y = (r+l)%N)

structure Plan (C : Type) (N : Int) where
  ok : C → Prop
  rank : C → Int
  x : C → Int
  y : C → Int
  code : Bool → C × Bool → Int
  next : C → C
  ranks : Complete ok N rank
  xs : Complete ok N x
  ys : Complete ok N y
  codes : ∀ b, Complete (fun a : C × Bool => ok a.1) (2*N) (code b)
  step : ∀ c, ok c → ok (next c) ∧ rank (next c) = (if rank c + 1 = N then 0 else rank c + 1)
  empty : ∀ c t b, ok c → (code b (c,t) = 2*N-1 ↔ t = true ∧ rank c + 1 = N)
  fit : ∀ c (t : Bool), ok c → Fits N (if t then x (next c) else x c) (y c) (code false (c,t)) (code true (c,t))

def Matching {V : Type} (f : V → V) : Prop := ∀ u, f (f u) = u ∧ f u ≠ u
def Compatible {V : Type} (f g : V → V) : Prop := ∀ u, f (g u) = g (f u)

structure Laws {V : Type} (N : Int) (right : V → Bool)
    (cross : Bool → Int → V → V) (inner : Int → Int → V → V) : Prop where
  crossMatch : ∀ b i, Inside N i → Matching (cross b i)
  innerMatch : ∀ l r, Inside (2*N-1) l → Inside (2*N-1) r → Matching (inner l r)
  crossSide : ∀ b i u, Inside N i → right u ≠ right (cross b i u)
  innerSide : ∀ l r u, Inside (2*N-1) l → Inside (2*N-1) r → right u = right (inner l r u)
  crossCover : ∀ u v, right u ≠ right v → ∃ b i, Inside N i ∧ cross b i u = v ∧
    ∀ b' j, Inside N j → cross b' j u = v → b' = b ∧ j = i
  innerCover : ∀ u v, u ≠ v → right u = right v → ∃ i, Inside (2*N-1) i ∧
    ∀ l r, Inside (2*N-1) l → Inside (2*N-1) r →
      (inner l r u = v ↔ (if right u then r else l) = i)
  plain : ∀ x y, Inside N x → Inside N y → Compatible (cross false x) (cross true y)
  insert : ∀ x y l r, Inside N x → Inside N y → Inside (2*N-1) l → Inside (2*N-1) r →
    Fits N x y l r → Compatible (cross false x) (inner l r) ∧ Compatible (cross true y) (inner l r)

/-- Transfer an abstract linearly indexed, cyclically compatible list of
factors to the natural-number indexing used by Good. -/
private theorem sequence_good {V A : Type} {M : Nat}
    {ok : A → Prop} {serial : A → Int}
    (t : Complete ok ((M-1 : Nat) : Int) serial)
    (factor : A → V → V)
    (hm : ∀ a, ok a → Matching (factor a))
    (hu : ∀ u v, u ≠ v → ∃ a, ok a ∧ factor a u = v ∧
      ∀ b, ok b → factor b u = v → b = a)
    (hc : ∀ a, ok a → ∃ b, ok b ∧
      serial b = (if serial a + 1 = ((M-1 : Nat) : Int) then 0 else serial a + 1) ∧
      Compatible (factor a) (factor b)) :
    ∃ f : Nat → V → V, Doubling.Good M f := by
  have inRange (i : Nat) (hi : i < M-1) : Inside ((M-1 : Nat) : Int) i := by
    unfold Inside
    omega
  let pick := fun (i : Nat) (hi : i < M-1) => Classical.choose (t.covers i (inRange i hi))
  have picked (i : Nat) (hi : i < M-1) :
      ok (pick i hi) ∧ serial (pick i hi) = i :=
    Classical.choose_spec (t.covers i (inRange i hi))
  let f : Nat → V → V := fun i => if hi : i < M-1 then factor (pick i hi) else id
  have atIndex (i : Nat) (hi : i < M-1) : f i = factor (pick i hi) := by
    dsimp only [f]
    rw [dif_pos hi]
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi u
    rw [atIndex i hi]
    exact hm _ (picked i hi).1 u
  · intro u v hne
    obtain ⟨a, ha, he, huniq⟩ := hu u v hne
    have hb := t.bounded a ha
    unfold Inside at hb
    let i := (serial a).toNat
    have hi : i < M-1 := by dsimp [i]; omega
    have eq : pick i hi = a := by
      apply t.unique _ _ (picked i hi).1 ha
      rw [(picked i hi).2]
      dsimp [i]
      omega
    refine ⟨i, hi, ?_, ?_⟩
    · rw [atIndex i hi, eq]
      exact he
    · intro j hj h
      rw [atIndex j hj] at h
      have hj' := huniq _ (picked j hj).1 h
      have hji := (picked j hj).2
      rw [hj'] at hji
      dsimp [i]
      omega
  · intro i hi u
    let j := if i+1 = M-1 then 0 else i+1
    have hj : j < M-1 := by dsimp only [j]; split <;> omega
    obtain ⟨a,ha,hpos,hcomm⟩ := hc _ (picked i hi).1
    have hja : pick j hj = a := by
      apply t.unique _ _ (picked j hj).1 ha
      rw [(picked j hj).2, hpos, (picked i hi).2]
      dsimp only [j]
      (repeat' split) <;> omega
    change f i (f j u) = f j (f i u)
    rw [atIndex i hi, atIndex j hj, hja]
    exact hcomm u

variable {V C : Type} {N : Int}
variable {right : V → Bool} {cross : Bool → Int → V → V} {inner : Int → Int → V → V}

/- ((c,t),g) uses the X or Y factor of cell c according as t is false
or true. Setting g to true selects the internal round after that factor.
The final cell has no internal round after Y. -/

private abbrev Stage (C : Type) := (C × Bool) × Bool

private def usable (p : Plan C N) (a : C × Bool) : Prop :=
  p.ok a.1 ∧ ¬ (a.2 = true ∧ p.rank a.1 + 1 = N)

private def live (p : Plan C N) (z : Stage C) : Prop :=
  if z.2 then usable p z.1 else p.ok z.1.1

private def number (p : Plan C N) (z : Stage C) : Int :=
  4 * p.rank z.1.1 + (if z.1.2 then 2 else 0) + (if z.2 then 1 else 0)

private theorem live_cell {p : Plan C N} {z : Stage C}
    (h : live p z) : p.ok z.1.1 := by
  obtain ⟨a,b⟩ := z
  cases b
  · exact h
  · change usable p a at h
    exact h.1

private theorem numbering (p : Plan C N) :
    Complete (live p) (4*N-1) (number p) := by
  constructor
  · rintro ⟨⟨c,t⟩,g⟩ hz
    have hr := p.ranks.bounded _ (live_cell hz)
    change Inside N (p.rank c) at hr
    unfold Inside at hr
    cases t <;> cases g <;> simp [live, usable, number, Inside] at hz ⊢ <;> omega
  · rintro ⟨⟨c,t⟩,g⟩ ⟨⟨d,s⟩,h⟩ ha hb he
    have eq : p.rank c = p.rank d := by
      cases t <;> cases g <;> cases s <;> cases h <;> simp [number] at he <;> omega
    have e := p.ranks.unique c d (live_cell ha) (live_cell hb) eq
    subst d
    cases t <;> cases g <;> cases s <;> cases h <;> simp [number] at he ⊢ <;> omega
  · intro i hi
    unfold Inside at hi
    have hi' : Inside N (i/4) := by unfold Inside; omega
    obtain ⟨c,hc,hr⟩ := p.ranks.covers _ hi'
    have alt : i = 4*p.rank c ∨ i = 4*p.rank c + 1 ∨
        i = 4*p.rank c + 2 ∨ i = 4*p.rank c + 3 := by omega
    rcases alt with h | h | h | h
    · exact ⟨((c,false),false), hc, by simp [number]; omega⟩
    · exact ⟨((c,false),true), by simp [live,usable,hc], by simp [number]; omega⟩
    · exact ⟨((c,true),false), hc, by simp [number]; omega⟩
    · have ne : p.rank c + 1 ≠ N := by omega
      exact ⟨((c,true),true), by simp [live,usable,hc,ne], by simp [number]; omega⟩

private def label (p : Plan C N) (t : Bool) : C → Int :=
  if t then p.y else p.x

private theorem labels (p : Plan C N) (t : Bool) : Complete p.ok N (label p t) := by
  cases t
  · exact p.xs
  · exact p.ys

private theorem small_code (p : Plan C N) {a : C × Bool} (ha : usable p a) (b : Bool) :
    Inside (2*N-1) (p.code b a) := by
  obtain ⟨c,t⟩ := a
  have hc : p.ok c := ha.1
  have hb := (p.codes b).bounded (c,t) hc
  have ne : p.code b (c,t) ≠ 2*N-1 := fun e => ha.2 ((p.empty c t b hc).mp e)
  unfold Inside at hb ⊢
  omega

private theorem code_live (p : Plan C N) {a : C × Bool} {b : Bool}
    (ha : p.ok a.1) (hb : Inside (2*N-1) (p.code b a)) : usable p a := by
  obtain ⟨c,t⟩ := a
  refine ⟨ha, ?_⟩
  intro h
  have e := (p.empty c t b ha).mpr h
  unfold Inside at hb
  omega

private theorem selected (p : Plan C N) (a : C × Bool) (b : Bool) :
    (if b then p.code true a else p.code false a) = p.code b a := by
  cases b <;> rfl

private def game (p : Plan C N) (X : Bool → Int → V → V) (I : Int → Int → V → V)
    (z : Stage C) : V → V :=
  if z.2 then I (p.code false z.1) (p.code true z.1)
  else X z.1.2 (label p z.1.2 z.1.1)

private theorem all_match (p : Plan C N) (L : Laws N right cross inner) :
    ∀ z, live p z → Matching (game p cross inner z) := by
  rintro ⟨a,g⟩ h
  cases g
  · exact L.crossMatch a.2 _ ((labels p a.2).bounded a.1 h)
  · change usable p a at h
    exact L.innerMatch _ _ (small_code p h false) (small_code p h true)

private theorem all_edges (p : Plan C N) (L : Laws N right cross inner) :
    ∀ u v, u ≠ v → ∃ z, live p z ∧ game p cross inner z u = v ∧
      ∀ w, live p w → game p cross inner w u = v → w = z := by
  intro u v hne
  by_cases hs : right u = right v
  · obtain ⟨i, hi, isRound⟩ := L.innerCover u v hne hs
    have hi' : Inside (2*N) i := by unfold Inside at hi ⊢; omega
    obtain ⟨a, ha, ea⟩ := (p.codes (right u)).covers i hi'
    have hab : Inside (2*N-1) (p.code (right u) a) := by rw [ea]; exact hi
    have ha' := code_live p ha hab
    refine ⟨(a,true), ha', ?_, ?_⟩
    · exact (isRound _ _ (small_code p ha' false) (small_code p ha' true)).mpr
        ((selected p a (right u)).trans ea)
    · rintro ⟨b,g⟩ hb he
      cases g
      · change p.ok b.1 at hb
        change cross b.2 (label p b.2 b.1) u = v at he
        have diff := L.crossSide b.2 _ u ((labels p b.2).bounded b.1 hb)
        rw [he] at diff
        exact False.elim (diff hs)
      · change usable p b at hb
        have hb' := (isRound _ _ (small_code p hb false) (small_code p hb true)).mp he
        rw [selected] at hb'
        have e := (p.codes (right u)).unique b a hb.1 ha (hb'.trans ea.symm)
        rw [e]
  · obtain ⟨t, i, hi, hmatch, huniq⟩ := L.crossCover u v hs
    obtain ⟨c, hc, ec⟩ := (labels p t).covers i hi
    refine ⟨((c,t),false), hc, ?_, ?_⟩
    · change cross t (label p t c) u = v
      rw [ec]
      exact hmatch
    · rintro ⟨⟨d,s⟩,g⟩ hd he
      cases g
      · change p.ok d at hd
        have bd := (labels p s).bounded d hd
        obtain ⟨hst,ei⟩ := huniq s _ bd he
        subst s
        have ed := (labels p t).unique d c hd hc (ei.trans ec.symm)
        rw [ed]
      · change usable p (d,s) at hd
        change inner (p.code false (d,s)) (p.code true (d,s)) u = v at he
        have sameHalf := L.innerSide _ _ u (small_code p hd false) (small_code p hd true)
        rw [he] at sameHalf
        exact False.elim (hs sameHalf)

private theorem reverse_compat {f g : V → V} (h : Compatible f g) : Compatible g f :=
  fun u => (h u).symm

private theorem all_steps (p : Plan C N) (L : Laws N right cross inner) :
    ∀ a, live p a → ∃ b, live p b ∧
      number p b = (if number p a + 1 = 4*N-1 then 0 else number p a + 1) ∧
      Compatible (game p cross inner a) (game p cross inner b) := by
  rintro ⟨⟨c,t⟩,g⟩ ha
  have hc : p.ok c := live_cell ha
  have hr := p.ranks.bounded c hc
  unfold Inside at hr
  obtain ⟨hn,hnr⟩ := p.step c hc
  have hx := p.xs.bounded c hc
  have hy := p.ys.bounded c hc
  have hx' := p.xs.bounded (p.next c) hn
  cases t
  · have hg : usable p (c,false) := ⟨hc, by simp⟩
    have hfit := L.insert _ _ _ _ hx hy (small_code p hg false) (small_code p hg true)
      (p.fit c false hc)
    cases g
    · refine ⟨((c,false),true), hg, ?_, hfit.1⟩
      simp only [number, Bool.false_eq_true, if_false, if_true]
      split <;> omega
    · refine ⟨((c,true),false), hc, ?_, reverse_compat hfit.2⟩
      simp only [number, Bool.false_eq_true, if_false, if_true]
      split <;> omega
  · by_cases hlast : p.rank c + 1 = N
    · rw [if_pos hlast] at hnr
      cases g
      · refine ⟨((p.next c,false),false), hn, ?_, reverse_compat (L.plain _ _ hx' hy)⟩
        simp only [number, Bool.false_eq_true, if_false, if_true]
        split <;> omega
      · change usable p (c,true) at ha
        exact False.elim (ha.2 ⟨rfl,hlast⟩)
    · rw [if_neg hlast] at hnr
      have hg : usable p (c,true) := ⟨hc, fun h => hlast h.2⟩
      have hfit := L.insert _ _ _ _ hx' hy (small_code p hg false) (small_code p hg true)
        (p.fit c true hc)
      cases g
      · refine ⟨((c,true),true), hg, ?_, hfit.2⟩
        simp only [number, Bool.false_eq_true, if_false, if_true]
        split <;> omega
      · refine ⟨((p.next c,false),false), hn, ?_, reverse_compat hfit.1⟩
        simp only [number, Bool.false_eq_true, if_false, if_true]
        split <;> omega

/-- The cells specify 4N - 1 rounds. The last Y meets the initial X
without an intervening internal round, and all other gaps are filled. -/
theorem assemble (hN : 1 ≤ N) (p : Plan C N) (L : Laws N right cross inner) :
    ∃ f : Nat → V → V, Doubling.Good (4*N.toNat) f := by
  have castN : (((4*N.toNat-1 : Nat)) : Int) = 4*N-1 := by omega
  have t : Complete (live p) (((4*N.toNat-1 : Nat)) : Int) (number p) := by
    rw [castN]
    exact numbering p
  apply sequence_good t (game p cross inner) (all_match p L) (all_edges p L)
  rw [castN]
  exact all_steps p L

end FourCycles.Assembly


/-! Conversion to Assembly.Plan, with standard representatives throughout. -/
namespace FourCycles.Ordering
open FourCycles.Assembly

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

private theorem rem_bounded {N : Int} (h : 1 ≤ N) (a : Int) : Inside N (a%N) :=
  ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

private theorem rem_fixed {N a : Int} (ha : Inside N a) : a%N = a :=
  Int.emod_eq_of_lt ha.1 ha.2

private theorem rem_translate (N a : Int) : (a+N)%N = a%N := by
  rw [Int.add_emod]
  simp

private theorem rem_same {N a b : Int} (e : same N a b) : a%N = b%N := by
  rcases e with eq | eq | eq
  · rw [eq]
  · rw [eq, rem_translate]
  · have h : b = a+N := by omega
    exact (rem_translate N a).symm.trans (congrArg (fun t => t%N) h.symm)

private theorem rem_wrap (N a : Int) : a%N = (wrap N a)%N := by
  apply rem_same
  unfold wrap same
  (repeat' split) <;> omega

private theorem rem_recover {N a b : Int} (t : Int) (e : a%N = b%N)
    (ha : Inside N (a+t)) (hb : Inside N (b+t)) : a+t = b+t := by
  have q : (a+t)%N = (b+t)%N :=
    (Int.add_emod a t N).trans
      ((congrArg (fun v => (v+t%N)%N) e).trans (Int.add_emod b t N).symm)
  exact (rem_fixed ha).symm.trans (q.trans (rem_fixed hb))

private theorem insertP {N u v s r : Int} (hN : 1 ≤ N) (ex : u = r-s)
    (ey : same N v (r+s)) :
    Fits N (u%N) (v%N) (s%N) (r%N) := by
  right
  refine ⟨rem_bounded hN _,rem_bounded hN _,?_,?_⟩
  · rw [ex]
    exact Int.sub_emod r s N
  · exact (rem_same ey).trans (Int.add_emod r s N)

/-! Orders coprime to six. The cell i has X(i), P(i,2i), Y(3i),
then H(i+1) unless this was the last cell. -/
private theorem plainRank (N : Int) : Complete (Inside N) N (fun i => i) :=
  ⟨fun _ h => h, fun _ _ _ _ h => h, fun y h => ⟨y,h,rfl⟩⟩

private theorem rem_small (N a : Int) (ha : 0 ≤ a) (ht : a < 3*N) :
    a%N = a ∨ a%N = a-N ∨ a%N = a-2*N := by
  by_cases h : a < N
  · exact Or.inl (rem_fixed ⟨ha,h⟩)
  have step : a%N = (a-N)%N := rem_same (by unfold same; omega)
  by_cases g : a < 2*N
  · exact Or.inr (Or.inl (step.trans (rem_fixed (by unfold Inside; omega))))
  have step' : (a-N)%N = (a-2*N)%N := rem_same (by unfold same; omega)
  exact Or.inr (Or.inr (step.trans (step'.trans (rem_fixed (by unfold Inside; omega)))))

private theorem timesThree (N : Int) (hN : 1 ≤ N) (h3 : N%3 ≠ 0) :
    Complete (Inside N) N (fun i => (3*i)%N) := by
  apply reindex (plainRank N)
  · exact fun _ _ => rem_bounded hN _
  · intro i j hi hj he
    unfold Inside at hi hj
    have hi' := rem_small N (3*i) (by omega) (by omega)
    have hj' := rem_small N (3*j) (by omega) (by omega)
    have r : N = 3*(N/3)+1 ∨ N = 3*(N/3)+2 := by omega
    omega

private def easyP (N : Int) (b : Bool) (i : Int) : Int :=
  if b then (2*i)%N else i

private theorem twice (N : Int) (hN : 1 ≤ N) (h2 : N%2 = 1) (b : Bool) :
    Complete (Inside N) N (easyP N b) := by
  cases b with
  | false => exact plainRank N
  | true =>
    apply reindex (plainRank N)
    · exact fun _ _ => rem_bounded hN _
    · intro i j hi hj he
      change (2*i)%N = (2*j)%N at he
      unfold Inside at hi hj
      have hi' := rem_small N (2*i) (by omega) (by omega)
      have hj' := rem_small N (2*j) (by omega) (by omega)
      have r : N = 2*(N/2)+1 := by omega
      have bi := rem_bounded hN (2*i)
      have bj := rem_bounded hN (2*j)
      unfold Inside at bi bj
      omega

private def easyCode (N : Int) (b : Bool) (a : Int × Bool) : Int :=
  if a.2 then N+a.1 else easyP N b a.1

private theorem easyCodes (N : Int) (hN : 1 ≤ N) (h2 : N%2 = 1) (b : Bool) :
    Complete (fun a : Int × Bool => Inside N a.1) (2*N) (easyCode N b) := by
  have t := twice N hN h2 b
  constructor
  · rintro ⟨i,u⟩ hi
    change Inside N i at hi
    have hb := t.bounded i hi
    cases u <;> simp [easyCode, Inside] at hi hb ⊢ <;> omega
  · rintro ⟨i,u⟩ ⟨j,v⟩ hi hj eq
    change Inside N i at hi
    change Inside N j at hj
    have bi := t.bounded i hi
    have bj := t.bounded j hj
    have equal : easyP N b i = easyP N b j → i = j := t.unique i j hi hj
    cases u <;> cases v <;> simp [easyCode, Inside] at hi hj bi bj eq ⊢
    all_goals first | exact equal eq | omega
  · intro y hy
    by_cases h : y < N
    · obtain ⟨i,hi,eq⟩ := t.covers y ⟨hy.1,h⟩
      exact ⟨(i,false),hi,eq⟩
    · unfold Inside at hy
      refine ⟨(y-N,true), ?_, ?_⟩
      · change Inside N (y-N)
        unfold Inside
        omega
      · change N+(y-N) = y
        omega

def easyPlan (N : Int) (hN : 1 ≤ N) (h2 : N%2 = 1) (h3 : N%3 ≠ 0) :
    Plan Int N where
  ok := Inside N
  rank := fun i => i
  x := fun i => i
  y := fun i => (3*i)%N
  code := easyCode N
  next := fun i => if i+1 = N then 0 else i+1
  ranks := plainRank N
  xs := plainRank N
  ys := timesThree N hN h3
  codes := easyCodes N hN h2
  step := by
    intro i hi
    refine ⟨?_, rfl⟩
    unfold Inside at hi ⊢
    split <;> omega
  empty := by
    intro i t b hi
    have hb := (twice N hN h2 b).bounded i hi
    cases t <;> simp [easyCode, Inside] at hb ⊢ <;> omega
  fit := by
    intro i t hi
    cases t with
    | false =>
      have e := insertP (u := i) (v := 3*i) (s := i) (r := 2*i)
        hN (by omega) (by unfold same; omega)
      rw [rem_fixed hi] at e
      exact e
    | true =>
      left
      change N+i = N+i ∧ N ≤ N+i
      unfold Inside at hi
      omega

/-! The exceptional plan. Transfer the shifted interval certificates to
standard residues. -/

private theorem positive (k : Int) (hk : 1 ≤ k) : 1 ≤ m k := by
  unfold m
  omega

private theorem standardX (k : Int) (hk : 1 ≤ k) :
    Complete (valid k) (m k) (fun c => (x k c)%m k) := by
  apply reindex (chronology k hk)
  · exact fun _ _ => rem_bounded (positive k hk) _
  · intro a b ha hb he
    have t := x_coverage k hk
    have xa := t.bounded a ha
    have xb := t.bounded b hb
    apply t.unique a b ha hb
    simp only [xCode, Inside] at xa xb ⊢
    change (x k a)%m k = (x k b)%m k at he
    have e := rem_recover (3*k-1) he (by unfold Inside; omega) (by unfold Inside; omega)
    omega

private theorem standardY (k : Int) (hk : 1 ≤ k) :
    Complete (valid k) (m k) (fun c => (y k c)%m k) := by
  apply reindex (chronology k hk)
  · exact fun _ _ => rem_bounded (positive k hk) _
  · intro a b ha hb he
    have t := y_coverage k hk
    apply t.unique a b ha hb
    have e (c : Cell) (hc : valid k c) : (y k c)%m k = yCode k c :=
      (rem_wrap _ _).trans (rem_fixed (t.bounded c hc))
    exact (e a ha).symm.trans (he.trans (e b hb))

def canonical (k : Int) (b : Bool) : Gap → Int
  | .empty => 2*m k-1
  | .h j => m k-1+j
  | .p s r => if b then r%m k else s%m k

private def old (k : Int) (b : Bool) (i : Int) : Int :=
  if b then i else if i < m k then (i+(3*k+1))%m k else i

private theorem restore (k : Int) (hk : 1 ≤ k) (b : Bool)
    (i : Int) (a : Gap) (ha : located k i a) :
    old k b (canonical k b a) = code k b a ∧
    Inside (2*m k) (canonical k b a) ∧
    (canonical k b a = 2*m k-1 ↔ a = .empty) := by
  have hp := positive k hk
  cases a with
  | empty =>
    cases b <;> simp [old, canonical, code, Inside]
    all_goals (repeat' split) <;> omega
  | h j =>
    simp only [located] at ha
    cases b <;> simp [old, canonical, code, Inside]
    all_goals (repeat' split) <;> omega
  | p s r =>
    cases b with
    | false =>
      have hs := rem_bounded hp s
      have hb : Inside (m k) (s+3*k+1) := p_bounds k hk false s r ha.1
      have eq : (s%m k+(3*k+1))%m k = s+3*k+1 := by
        have h := Int.add_emod s (3*k+1) (m k)
        have g := Int.add_emod (s%m k) (3*k+1) (m k)
        rw [rem_fixed hs] at g
        have hl : Inside (m k) (s+(3*k+1)) := by unfold Inside at hb ⊢; omega
        exact (g.trans h.symm).trans ((rem_fixed hl).trans (by omega))
      simp only [old, canonical, code, pCode, Bool.false_eq_true, if_false, if_pos hs.2]
      refine ⟨eq, ?_, ?_⟩
      · unfold Inside at hs ⊢
        omega
      · have e : s%m k ≠ 2*m k-1 := by unfold Inside at hs; omega
        simp [e]
    | true =>
      have hr := rem_bounded hp r
      have hb : Inside (m k) (wrap (m k) r) := p_bounds k hk true s r ha.1
      have eq := (rem_wrap (m k) r).trans (rem_fixed hb)
      simp only [old, canonical, code, pCode, if_true]
      refine ⟨eq, ?_, ?_⟩
      · unfold Inside at hr ⊢
        omega
      · have e : r%m k ≠ 2*m k-1 := by unfold Inside at hr; omega
        simp [e]

private theorem standardCodes (k : Int) (hk : 1 ≤ k) (b : Bool) :
    Complete (available k) (2*m k) (fun a => canonical k b (gap k a)) := by
  apply reindex (positions k hk)
  · intro a ha
    exact (restore k hk b _ _ (location k hk a ha)).2.1
  · intro a c ha hc eq
    apply (internal_coverage k hk b).unique a c ha hc
    have ea := (restore k hk b _ _ (location k hk a ha)).1
    have ec := (restore k hk b _ _ (location k hk c hc)).1
    exact ea.symm.trans ((congrArg (old k b) eq).trans ec)

private theorem standardFit (k : Int) (hk : 1 ≤ k) (u v : Int)
    (a : Gap) (h : fits k u v a) :
    Fits (m k) (u%m k) (v%m k) (canonical k false a) (canonical k true a) := by
  have hp := positive k hk
  cases a with
  | empty =>
    left
    exact ⟨rfl, show m k ≤ 2*m k-1 by omega⟩
  | h j =>
    left
    simp only [fits] at h
    exact ⟨rfl, show m k ≤ m k-1+j by omega⟩
  | p s r => exact insertP hp h.1 h.2

def exceptionalPlan (k : Int) (hk : 1 ≤ k) : Plan Cell (m k) where
  ok := valid k
  rank := rank k
  x := fun c => (x k c)%m k
  y := fun c => (y k c)%m k
  code := fun b a => canonical k b (gap k a)
  next := nextCell k
  ranks := chronology k hk
  xs := standardX k hk
  ys := standardY k hk
  codes := standardCodes k hk
  step := successor k hk
  empty := by
    intro c t b hc
    have e := (restore k hk b _ _ (location k hk (c,t) hc)).2.2
    have g := gap_fits k hk c hc
    have last : c = Cell.last ↔ rank k c + 1 = m k := by
      constructor
      · intro eq
        subst c
        simp only [rank, m]
        omega
      · intro eq
        apply (chronology k hk).unique c Cell.last hc trivial
        change rank k c = 6*k+2
        unfold m at eq
        omega
    refine e.trans ?_
    cases t with
    | false => simp [gap,g.2.2.1]
    | true => simpa [gap] using g.2.2.2.trans last
  fit := by
    intro c t hc
    have g := gap_fits k hk c hc
    cases t with
    | false => exact standardFit k hk _ _ _ g.1
    | true => exact standardFit k hk _ _ _ g.2.1

end FourCycles.Ordering


/-!
Partner maps for odd m. In half b let p_i have coordinates (false,-2i)
and q_i have coordinates (true,2i). A shift T x gives X, a reflection
R y with a letter swap gives Y. Sums for an internal factor P_s are 2s.
A mixed edge of H has nonzero displacement from p to q.
-/
namespace FourCycles.Partners
open FourCycles.Ordering FourCycles.Assembly

set_option maxHeartbeats 1000000

variable {m : Nat} [NeZero m]
abbrev V (n : Nat) := Bool × Bool × Fin n
def v (z : Fin m) : Int := z.val
def res (a : Int) : Fin m :=
  ⟨(a % (m : Int)).toNat, by
    have hn := NeZero.ne m
    have h := Int.emod_lt_of_pos a (show (0:Int) < m by omega)
    omega⟩

omit [NeZero m] in
theorem vbd (z : Fin m) : Inside m (v z) := by
  unfold Inside v
  omega

@[simp] theorem vres (a : Int) : v (res a : Fin m) = a % (m : Int) := by
  have hn := NeZero.ne m
  have e := Int.emod_nonneg a (show (m:Int) ≠ 0 by omega)
  unfold v res
  simp only
  omega

omit [NeZero m] in
theorem vmod (z : Fin m) : v z % (m:Int) = v z :=
  Int.emod_eq_of_lt (vbd z).1 (vbd z).2

omit [NeZero m] in
theorem vext {z w : Fin m} (h : v z = v w) : z = w := by
  unfold v at h
  exact Fin.ext (by omega)

@[simp] theorem resv (z : Fin m) : res (v z) = z :=
  vext (by rw [vres, vmod])

theorem bounded (m : Nat) [NeZero m] (a : Int) :
    Inside m (a % (m:Int)) := by
  simpa only [vres] using (vbd (res a : Fin m))

theorem addL (a b m : Int) : (a%m + b)%m = (a+b)%m := by
  rw [Int.add_emod (a%m) b, Int.emod_emod, ← Int.add_emod]
theorem addR (a b m : Int) : (a + b%m)%m = (a+b)%m := by
  rw [Int.add_comm, addL, Int.add_comm]
theorem subL (a b m : Int) : (a%m - b)%m = (a-b)%m := by
  rw [Int.sub_eq_add_neg, addL, ← Int.sub_eq_add_neg]
theorem subR (a b m : Int) : (a - b%m)%m = (a-b)%m := by
  rw [Int.sub_emod a (b%m), Int.emod_emod, ← Int.sub_emod]

def T (d : Int) (z : Fin m) := (res (v z + d) : Fin m)
def R (s : Int) (z : Fin m) := (res (s - v z) : Fin m)

@[simp] theorem vt (d : Int) (z : Fin m) : v (T d z) = (v z + d) % (m:Int) :=
  vres _
@[simp] theorem vr (d : Int) (z : Fin m) : v (R d z) = (d - v z) % (m:Int) :=
  vres _

theorem tb (a b : Int) (z : Fin m) (h : a+b = 0) : T a (T b z) = z := by
  apply vext
  rw [vt, vt, addL, show v z + b + a = v z by omega, vmod]
@[simp] theorem rr (a : Int) (z : Fin m) : R a (R a z) = z := by
  apply vext
  rw [vr, vr, subR, show a - (a - v z) = v z by omega, vmod]

theorem tt (a b : Int) (z : Fin m) : T a (T b z) = T b (T a z) := by
  apply vext
  simp only [vt, addL]
  rw [show v z + b + a = v z + a + b by omega]

theorem rt (a b c : Int) (z : Fin m) (h : b+c=0) :
    R a (T b z) = T c (R a z) := by
  apply vext
  simp only [vr, vt, addL, subR]
  rw [show a - (v z + b) = a - v z + c by omega]

theorem tiff (d : Int) (z w : Fin m) :
    T d z = w ↔ d % (m:Int) = (v w - v z) % (m:Int) := by
  constructor
  · rintro rfl
    rw [vt, subL, show v z + d - v z = d by omega]
  · intro e
    apply vext
    rw [vt, ← addR (v z) d, e, addR, show v z + (v w - v z) = v w by omega, vmod]

theorem riff (d : Int) (z w : Fin m) :
    R d z = w ↔ d % (m:Int) = (v w + v z) % (m:Int) := by
  constructor
  · rintro rfl
    rw [vr, addL, show d - v z + v z = d by omega]
  · intro e
    apply vext
    rw [vr, ← subL d (v z), e, subL, show v w + v z - v z = v w by omega, vmod]

theorem tneg (d : Int) (z w : Fin m) :
    T (-d) z = w ↔ T d w = z := by
  constructor
  · rintro rfl
    exact tb _ _ _ (by omega)
  · intro h
    rw [← h, tb _ _ _ (by omega)]

def shift (b : Bool) (i : Int) := if b then -i else i
def delta (b : Bool) (z w : Fin m) := if b then v z - v w else v w - v z

theorem directed (i : Int) (b : Bool) (z w : Fin m) :
    T (shift b i) z = w ↔ i % (m:Int) = delta b z w % (m:Int) := by
  cases b
  · exact tiff i z w
  · exact (tneg _ _ _).trans (tiff _ _ _)

theorem deltaZero (b : Bool) (z w : Fin m) :
    delta b z w % (m:Int) = 0 ↔ z = w := by
  have hz := directed 0 b z w
  have h0 : T (shift b 0) z = z := by cases b <;> simp [shift, T]
  rw [h0, Int.zero_emod] at hz
  exact (eq_comm.trans hz.symm)

theorem twice (hm : m%2=1) (z w : Fin m) :
    ∃ i, Inside m i ∧ ∀ j, Inside m j → (R (2*j) z = w ↔ j = i) := by
  let t := (v w + v z) % (m:Int)
  have ht : Inside m t := bounded m _
  unfold Inside at ht
  refine ⟨if t%2=0 then t/2 else (t+m)/2, by unfold Inside; split <;> omega, ?_⟩
  intro j hj
  rw [riff]
  change (2*j) % (m:Int) = t ↔ _
  unfold Inside at hj
  by_cases h : 2*j < (m:Int)
  · rw [Int.emod_eq_of_lt (by omega) h]
    split <;> omega
  · rw [show 2*j = (2*j-m) + (m:Int) by omega, Int.add_emod,
      Int.emod_self, Int.add_zero, Int.emod_emod,
      Int.emod_eq_of_lt (by omega) (by omega)]
    split <;> omega

def X (b : Bool) (x : Int) (u : Bool × Fin m) : Bool × Fin m :=
  (u.1,T (shift b x) u.2)
def Y (y : Int) (u : Bool × Fin m) : Bool × Fin m :=
  (!u.1,R y u.2)
def P (i : Int) (u : Bool × Fin m) : Bool × Fin m :=
  (if R (2*i) u.2 = u.2 then !u.1 else u.1, R (2*i) u.2)
def H (d : Int) (u : Bool × Fin m) : Bool × Fin m :=
  (!u.1, T (shift u.1 d) u.2)
def slot (i : Int) (u : Bool × Fin m) : Bool × Fin m :=
  if i < (m:Int) then P i u else H (i-m+1) u

def cross (a : Bool) (i : Int) (u : V m) : V m :=
  (!u.1, if a then Y i u.2 else X u.1 i u.2)
def inner (l r : Int) (u : V m) : V m :=
  (u.1, slot (if u.1 then r else l) u.2)

theorem crossMatch (a : Bool) (i : Int) : Matching (cross (m:=m) a i) := by
  rintro ⟨b,u⟩
  cases a <;> cases b <;> simp [cross, X, Y, shift, tb (-i) i _ (by omega), tb i (-i) _ (by omega)]

theorem slotMatch (i : Int) : Matching (slot (m:=m) i) := by
  rintro ⟨b,z⟩
  by_cases h : i < (m:Int)
  · by_cases e : R (2*i) z = z
    · cases b <;> simp [slot, h, P, e]
    · have ne := Ne.symm e
      simp [slot, h, P, e, ne]
  · let d : Int := i-m+1
    have h1 := tb (-d) d z (by omega)
    have h2 := tb d (-d) z (by omega)
    dsimp [d] at h1 h2
    cases b <;> simp [slot, h, H, shift, h1, h2]

theorem innerMatch (l r : Int) : Matching (inner (m:=m) l r) := by
  rintro ⟨b,u⟩
  have e := slotMatch (if b then r else l) u
  exact ⟨congrArg (fun t => (b,t)) e.1, fun h => e.2 (congrArg Prod.snd h)⟩

theorem crossCover (u v' : V m) (hne : u.1 ≠ v'.1) :
    ∃ a i, Inside m i ∧ cross a i u = v' ∧
    ∀ a' j, Inside m j → cross a' j u = v' → a' = a ∧ j = i := by
  obtain ⟨b,c,z⟩ := u
  obtain ⟨b',c',w⟩ := v'
  change b ≠ b' at hne
  have h : (!b) = b' := by cases b <;> cases b' <;> simp_all
  subst b'
  by_cases e : c = c'
  · subst c'
    refine ⟨false,delta b z w % (m:Int), bounded m _, ?_, ?_⟩
    · simp [cross, X, directed]
    · intro a' j hj he
      have hj' := Int.emod_eq_of_lt hj.1 hj.2
      cases a' <;> cases c <;> simp [cross, X, Y, directed, hj'] at he ⊢ <;> exact he
  · have hc : (!c) = c' := by cases c <;> cases c' <;> simp_all
    subst c'
    refine ⟨true,(v w + v z) % (m:Int), bounded m _, ?_, ?_⟩
    · simp [cross, Y, riff]
    · intro a' j hj he
      have hj' := Int.emod_eq_of_lt hj.1 hj.2
      cases a' <;> cases c <;> simp [cross, X, Y, riff, hj'] at he ⊢ <;> exact he

theorem slotCover (hm : m%2=1) (u w' : Bool × Fin m) (hne : u ≠ w') :
    ∃ i, Inside (2*(m:Int)-1) i ∧
      ∀ j, Inside (2*(m:Int)-1) j → (slot j u = w' ↔ j = i) := by
  obtain ⟨c,z⟩ := u
  obtain ⟨d,w⟩ := w'
  obtain ⟨i,hi,hi'⟩ := twice hm z w
  by_cases hc : c = d
  · subst d
    have hw : z ≠ w := fun e => hne (by rw [e])
    refine ⟨i, by unfold Inside at *; omega, ?_⟩
    intro j hj
    by_cases hj' : j < (m:Int)
    · have he := hi' j ⟨hj.1,hj'⟩
      by_cases e : R (2*j) z = w
      · exact ⟨fun _ => he.mp e,fun _ => by simp [slot, hj', P, e, Ne.symm hw]⟩
      · have hn := mt he.mpr e
        simp [slot, hj', P, e, hn]
    · have hn : j ≠ i := by unfold Inside at *; omega
      cases c <;> simp [slot, hj', H, hn]
  have hd : (!c) = d := by cases c <;> cases d <;> simp_all
  subst d
  by_cases hw : z = w
  · subst w
    refine ⟨i, by unfold Inside at *; omega, ?_⟩
    intro j hj
    by_cases hj' : j < (m:Int)
    · have he := hi' j ⟨hj.1,hj'⟩
      by_cases e : R (2*j) z = z
      · exact ⟨fun _ => he.mp e,fun _ => by simp [slot, hj', P, e]⟩
      · have hn := mt he.mpr e
        simp [slot, hj', P, e, hn]
    · have hn : j ≠ i := by unfold Inside at *; omega
      have hdj : Inside m (j-m+1) := by unfold Inside at *; omega
      have hne' : T (shift c (j-m+1)) z ≠ z := by
        rw [Ne, directed, Int.emod_eq_of_lt hdj.1 hdj.2, (deltaZero c z z).mpr rfl]
        omega
      simp [slot, hj', H, hn, hne']
  have hn := mt (deltaZero c z w).mp hw
  have hb := bounded m (delta c z w)
  unfold Inside at hb
  refine ⟨(delta c z w % (m:Int))+m-1, by unfold Inside; omega, ?_⟩
  intro j hj
  by_cases hj' : j < (m:Int)
  · have e : j ≠ (delta c z w % (m:Int))+m-1 := by omega
    by_cases he : R (2*j) z = w
    · cases c <;> simp [slot, hj', P, he, Ne.symm hw, e]
    · simp [slot, hj', P, he, e]
  · have hdj : Inside m (j-m+1) := by unfold Inside at *; omega
    simp [slot, hj', H, directed, Int.emod_eq_of_lt hdj.1 hdj.2]
    omega

theorem innerCover (hm : m%2=1) (u w : V m) (hne : u ≠ w) (he : u.1 = w.1) :
    ∃ i, Inside (2*(m:Int)-1) i ∧
    ∀ l r, Inside (2*(m:Int)-1) l → Inside (2*(m:Int)-1) r →
      (inner l r u = w ↔ (if u.1 then r else l) = i) := by
  obtain ⟨b,x⟩ := u
  obtain ⟨b',y⟩ := w
  change b = b' at he
  subst b'
  have h : x ≠ y := fun e => hne (by rw [e])
  obtain ⟨i,hi,hj⟩ := slotCover hm x y h
  refine ⟨i,hi,?_⟩
  intro l r hl hr
  cases b <;> simp [inner, hj l hl, hj r hr]

theorem plain (x y : Int) : Compatible (cross (m:=m) false x) (cross true y) := by
  rintro ⟨b,c,z⟩
  cases b <;> simp [cross, X, Y, shift, rt y x (-x) z (by omega), rt y (-x) x z (by omega)]

theorem pinX (l r : Int) (u : Bool × Fin m) :
    X false ((r-l) % (m:Int)) (P l u) = P r (X false ((r-l) % (m:Int)) u) := by
  obtain ⟨b,z⟩ := u
  let x := (r-l) % (m:Int)
  have h : R (2*r) (T x z) = T x (R (2*l) z) := by
    apply vext
    simp only [vr, vt, x, subR, addL, addR]
    rw [show 2*r - (v z + (r-l)) = 2*l - v z + (r-l) by omega]
  have test : R (2*r) (T x z) = T x z ↔ R (2*l) z = z := by
    rw [h]
    constructor
    · intro e
      have g := congrArg (T (-x)) e
      rw [tb _ _ _ (by omega), tb _ _ _ (by omega)] at g
      exact g
    · intro e
      rw [e]
  change X false x (P l (b,z)) = P r (X false x (b,z))
  simp only [X, P, shift, Bool.false_eq_true, if_false, test]
  rw [h]

theorem pinY (l r : Int) (u : Bool × Fin m) :
    Y ((r+l) % (m:Int)) (P l u) = P r (Y ((r+l) % (m:Int)) u) := by
  obtain ⟨b,z⟩ := u
  let y := (r+l) % (m:Int)
  have h : R (2*r) (R y z) = R y (R (2*l) z) := by
    apply vext
    simp only [vr, y, subR, subL]
    rw [show 2*r - (r+l - v z) = r+l - (2*l - v z) by omega]
  have test : R (2*r) (R y z) = R y z ↔ R (2*l) z = z := by
    rw [h]
    constructor
    · intro e
      have g := congrArg (R y) e
      simpa only [rr] using g
    · intro e
      rw [e]
  change Y y (P l (b,z)) = P r (Y y (b,z))
  simp only [P,Y,test]
  rw [h]
  split <;> rfl

theorem front (x y l r : Int) (fit : Fits m x y l r) (u : Bool × Fin m) :
    X false x (slot l u) = slot r (X false x u) ∧
    Y y (slot l u) = slot r (Y y u) := by
  rcases fit with ⟨e,h⟩ | ⟨hl,hr,ex,ey⟩
  · subst r
    have hn : ¬l < (m:Int) := by omega
    obtain ⟨b,z⟩ := u
    let d : Int := l-m+1
    have h1 := rt y d (-d) z (by omega)
    have h2 := rt y (-d) d z (by omega)
    dsimp [d] at h1 h2
    cases b <;> simp [slot, hn, X, Y, H, shift, tt x, h1, h2]
  · subst x
    subst y
    simp only [slot, if_pos hl.2, if_pos hr.2]
    exact ⟨pinX l r u, pinY l r u⟩

theorem full (a : Bool) (i l r : Int)
    (h : ∀ u : Bool × Fin m, cross a i (inner l r (false,u)) =
      inner l r (cross a i (false,u))) :
    Compatible (cross (m:=m) a i) (inner l r) := by
  rintro ⟨b,z⟩
  cases b
  · exact h z
  · let u : V m := (true,z)
    have g : cross a i (inner l r (cross a i u)) =
        inner l r (cross a i (cross a i u)) := h (cross a i u).2
    rw [(crossMatch a i u).1] at g
    have e := congrArg (cross a i) g
    rw [(crossMatch a i _).1] at e
    exact e.symm

theorem laws (hm : m%2=1) : Laws (m:Int) (Prod.fst (β:=Bool × Fin m))
    cross inner := by
  refine ⟨fun a i _ => crossMatch a i, fun l r _ _ => innerMatch l r,
    ?_, fun _ _ _ _ _ => rfl, crossCover, innerCover hm, fun x y _ _ => plain x y, ?_⟩
  · rintro a i ⟨b,z⟩ _
    cases b <;> simp [cross]
  · intro x y l r _ _ _ _ fit
    constructor
    · apply full
      intro u
      exact congrArg (fun t => (true,t)) (front x y l r fit u).1
    · apply full
      intro u
      exact congrArg (fun t => (true,t)) (front x y l r fit u).2

end FourCycles.Partners


/-! The all-orders statement and the scheduling parity calculation. -/
namespace FourCycles
open Doubling Assembly

theorem oddBase (m : Nat) (hm : 5 ≤ m) (ho : m%2=1) :
    ∃ f : Nat → Partners.V m → Partners.V m, Good (4*m) f := by
  letI : NeZero m := ⟨by omega⟩
  have make {C : Type} (p : Plan C (m:Int)) := assemble (by omega) p (Partners.laws ho)
  by_cases h3 : (m:Int)%3 = 0
  · let k : Int := ((m:Int)-3)/6
    have hk : 1 ≤ k := by dsimp [k]; omega
    have he : (m:Int) = Ordering.m k := by unfold Ordering.m; dsimp [k]; omega
    have plan : Plan Ordering.Cell (m:Int) := by
      rw [he]
      exact Ordering.exceptionalPlan k hk
    exact make plan
  · exact make (Ordering.easyPlan m (by omega) (by omega) h3)

/-- A partition of all pairs into a cyclic sequence of perfect matchings,
in partner notation. The two consecutive fixed-point-free involutions commute,
including at wraparound. Since each pair occurs once, their orbits are squares. -/
theorem four_cycles (n : Nat) (hn : 4 ≤ n) :
    (∃ f : Nat → Fin n → Fin n, Good n f) ↔ 4 ∣ n := by
  constructor
  · rintro ⟨f,hf⟩
    exact Necessity.necessity hn hf
  · rintro ⟨m,rfl⟩
    exact Conclusion.sufficiency oddBase m (by omega)

/-- Counts of games using two consecutive source positions in the
preceding round. The right boundary forces an even number of positions. -/
theorem scheduling_parity (k : Nat) (x : Nat → Nat) (h0 : x 0 = 0)
    (hk : x k = 0) (step : ∀ i, i < k → x i + x (i+1) = 2) :
    k%2 = 0 ∧ ∀ i, i ≤ k → x i = 2*(i%2) := by
  have h : ∀ i, i ≤ k → x i = 2*(i%2) := by
    intro i
    induction i with
    | zero => intro _; exact h0
    | succ i ih =>
      intro hi
      have h' := ih (by omega)
      have h'' := step i hi
      omega
  have h' := h k (Nat.le_refl k)
  exact ⟨by omega,h⟩

end FourCycles

#print axioms FourCycles.four_cycles
#print axioms FourCycles.scheduling_parity


/-!
An explicit graph statement. At every vertex, two consecutive rounds
alternate around a four-cycle with four pairwise distinct vertices.
The existence theorem below does not assume commutation.
-/
namespace FourCycles
open Doubling

def Square {V : Type} (p q : V → V) (x : V) : Prop :=
  ∃ a b c, x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    p x = a ∧ q a = b ∧ p b = c ∧ q c = x

theorem square_iff {V : Type} {p q : V → V}
    (hp : ∀ x, p (p x) = x ∧ p x ≠ x) (hq : ∀ x, q (q x) = x ∧ q x ≠ x)
    (hd : ∀ x, p x ≠ q x) (x : V) : Square p q x ↔ p (q x) = q (p x) := by
  constructor
  · rintro ⟨a,b,c,_,_,_,_,_,_,h₁,h₂,h₃,h₄⟩
    have hc : q x = c := (congrArg q h₄).symm.trans (hq c).1
    rw [h₁,h₂,hc,← h₃,(hp b).1]
  · intro h
    have hxb : x ≠ q (p x) := by
      intro e
      have g := congrArg q e
      rw [(hq (p x)).1] at g
      exact hd x g.symm
    have hbc : q (p x) ≠ q x := by
      rw [← h]
      exact (hp (q x)).2
    refine ⟨p x,q (p x),q x,Ne.symm (hp x).2,hxb,Ne.symm (hq x).2,
      Ne.symm (hq (p x)).2,hd x,hbc,rfl,rfl,?_,(hq x).1⟩
    rw [← h,(hp (q x)).1]

/-- The vertices are Fin n and the rounds have indices 0 through n-2.
The last round is followed by round 0. -/
def CyclicFactorization (n : Nat) (f : Nat → Fin n → Fin n) : Prop :=
  (∀ i, i < n-1 → ∀ x, f i (f i x) = x ∧ f i x ≠ x) ∧
  (∀ x y, x ≠ y → ∃ i, i < n-1 ∧ f i x = y ∧ ∀ j, j < n-1 → f j x = y → j = i) ∧
  (∀ i, i < n-1 → ∀ x, Square (f i) (f (if i+1 = n-1 then 0 else i+1)) x)

theorem graph_iff {n : Nat} (hn : 4 ≤ n) (f : Nat → Fin n → Fin n) :
    CyclicFactorization n f ↔ Good n f := by
  have convert
      (pair : ∀ i, i < n-1 → ∀ x, f i (f i x) = x ∧ f i x ≠ x)
      (cover : ∀ x y, x ≠ y → ∃ i, i < n-1 ∧ f i x = y ∧ ∀ j, j < n-1 → f j x = y → j = i)
      (i : Nat) (hi : i < n-1) (x : Fin n) :
      Square (f i) (f (if i+1 = n-1 then 0 else i+1)) x ↔
      f i (f (if i+1 = n-1 then 0 else i+1) x) =
      f (if i+1 = n-1 then 0 else i+1) (f i x) := by
    let j := if i+1 = n-1 then 0 else i+1
    have hj : j < n-1 := by dsimp [j]; split <;> omega
    have diff : ∀ y, f i y ≠ f j y := by
      intro y h
      obtain ⟨a,_,_,unique⟩ := cover y (f i y) (Ne.symm (pair i hi y).2)
      have e : i = j := (unique i hi rfl).trans (unique j hj h.symm).symm
      dsimp [j] at e
      split at e <;> omega
    exact square_iff (pair i hi) (pair j hj) diff x
  constructor
  · rintro ⟨p,c,s⟩
    exact ⟨p,c,fun i hi x => (convert p c i hi x).mp (s i hi x)⟩
  · rintro ⟨p,c,s⟩
    exact ⟨p,c,fun i hi x => (convert p c i hi x).mpr (s i hi x)⟩

/-- The conjectured spectrum of sequentially uniform one-factorizations
of type (4,...,4), with the wraparound condition. -/
theorem spectrum (n : Nat) (hn : 4 ≤ n) :
    (∃ f : Nat → Fin n → Fin n, CyclicFactorization n f) ↔ 4 ∣ n := by
  rw [← four_cycles n hn]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f, (graph_iff hn f).mp hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f, (graph_iff hn f).mpr hf⟩

end FourCycles

#print axioms FourCycles.spectrum


/-!
Single-court schedules. Slot indices are zero-based. A prefix of length t
ends immediately before slot t. The function last records a slot plus one,
reserving zero for a team that has yet to play.
-/
namespace Timed

variable {n : Nat}

def games (n : Nat) := (n-1)*(n/2)

def Two (p : Fin n → Prop) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧ ∀ z, p z ↔ z = x ∨ z = y

def Season (s : Nat → Fin n → Prop) : Prop :=
  (∀ t, t < games n → Two (s t)) ∧
  (∀ x y, x ≠ y → ∃ t, t < games n ∧ s t x ∧ s t y ∧
    ∀ u, u < games n → s u x → s u y → u = t)

noncomputable section
open scoped Classical

def count (s : Nat → Fin n → Prop) : Nat → Fin n → Nat
  | 0, _ => 0
  | t+1, x => count s t x + (if s t x then 1 else 0)

def last (s : Nat → Fin n → Prop) : Nat → Fin n → Nat
  | 0, _ => 0
  | t+1, x => if s t x then t+1 else last s t x

def rest (s : Nat → Fin n → Prop) (t : Nat) (x : Fin n) := t - last s t x

end

def Consecutive (a b : Nat) := a+1 = b ∨ b+1 = a

structure Optimal (s : Nat → Fin n → Prop) : Prop where
  season : Season s
  gap : ∀ t, t ≤ games n → ∀ x y, count s t x ≤ count s t y + 1
  rests : ∀ t, t < games n → ∀ x y, x ≠ y → s t x → s t y →
    rest s t x ≤ rest s t y + 1
  tightG : ∃ t, t ≤ games n ∧ ∃ x y, count s t x = count s t y + 1
  tightR : ∃ t, t < games n ∧ ∃ x y, x ≠ y ∧ s t x ∧ s t y ∧
    Consecutive (rest s t x) (rest s t y)

structure Repeats (s : Nat → Fin n → Prop) : Prop where
  period : ∀ t x, s (t + games n) x ↔ s t x
  gap : ∀ t x y, count s t x ≤ count s t y + 1
  rests : ∀ t, n/2 ≤ t → ∀ x y, x ≠ y → s t x → s t y →
    Consecutive (rest s t x) (rest s t y)

def Factorization (f : Nat → Fin n → Fin n) : Prop :=
  (∀ i, i < n-1 → ∀ x, f i (f i x) = x ∧ f i x ≠ x) ∧
  (∀ x y, x ≠ y → ∃ i, i < n-1 ∧ f i x = y ∧
    ∀ j, j < n-1 → f j x = y → j = i)

def Linear (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) : Prop :=
  (∀ i, i < n-1 → ∀ x, pos i x < n/2) ∧
  (∀ i, i < n-1 → ∀ x y, pos i x = pos i y ↔ x = y ∨ f i x = y) ∧
  (∀ i, i+1 < n-1 → ∀ x, Consecutive (pos i x) (pos i (f (i+1) x)))

def Indexed (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) : Prop :=
  (∀ i, i < n-1 → ∀ x, pos i x < n/2) ∧
  (∀ i, i < n-1 → ∀ x y, pos i x = pos i y ↔ x = y ∨ f i x = y) ∧
  (∀ i, i < n-1 → ∀ x,
    let y := f (if i+1 = n-1 then 0 else i+1) x
    pos i x + 1 = pos i y ∨ pos i y + 1 = pos i x)

def slot (pos : Nat → Fin n → Nat) (i : Nat) (x : Fin n) :=
  i*(n/2) + pos (i%(n-1)) x

def play (pos : Nat → Fin n → Nat) (t : Nat) (x : Fin n) : Prop :=
  ∃ i, slot pos i x = t

end Timed


/-!
Prefix identities and finite sums, used for both directions of the
single-court theorem. A weighted tally counts appearances, assigning one
fixed nonnegative integer weight to each team.
-/
namespace Timed
noncomputable section
open scoped Classical

variable {n : Nat} {s : Nat → Fin n → Prop}

theorem count_mono (s : Nat → Fin n → Prop) (x : Fin n) {a b : Nat}
    (h : a ≤ b) : count s a x ≤ count s b x := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            exact Nat.le_refl _
  | succ b ih =>
    by_cases he : a = b+1
    · subst a
      exact Nat.le_refl _
    · rw [count]
      exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

theorem last_same (s : Nat → Fin n → Prop) (x : Fin n) {a b : Nat}
    (h : a ≤ b) (he : count s b x = count s a x) :
    last s b x = last s a x := by
  induction b with
  | zero => have : a = 0 := by omega
            subst a
            rfl
  | succ b ih =>
    by_cases hab : a = b+1
    · subst a
      rfl
    · have hle : a ≤ b := by omega
      have hm := count_mono s x hle
      rw [count] at he
      rw [last]
      by_cases hp : s b x
      · rw [if_pos hp] at he
        omega
      · rw [if_neg hp] at he ⊢
        exact ih hle (by omega)

theorem last_witness (s : Nat → Fin n → Prop) (x : Fin n) (t : Nat)
    (h : 0 < count s t x) : ∃ u, u < t ∧ s u x ∧ last s t x = u+1 := by
  induction t with
  | zero => simp [count] at h
  | succ t ih =>
    by_cases hp : s t x
    · exact ⟨t, by omega, hp, by rw [last, if_pos hp]⟩
    · rw [count, if_neg hp] at h
      obtain ⟨u,hu,hp',he⟩ := ih (by omega)
      exact ⟨u, by omega, hp', by rw [last, if_neg hp, he]⟩

theorem last_le (s : Nat → Fin n → Prop) (t : Nat) (x : Fin n) :
    last s t x ≤ t := by
  induction t with
  | zero => simp [last]
  | succ t ih => rw [last]; split <;> omega

theorem players (n : Nat) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ x, x ∈ l) ∧ l.length = n := by
  obtain ⟨l,nd,len,mem⟩ := Necessity.enumerate (n := n) n (Nat.le_refl n)
  exact ⟨l,nd,fun x => (mem x).mpr x.isLt,len⟩

def total : List (Fin n) → (Fin n → Nat) → Nat
  | [], _ => 0
  | x::l, w => w x + total l w

theorem total_eq (l : List (Fin n)) {v w : Fin n → Nat}
    (h : ∀ x, v x = w x) : total l v = total l w := by
  rw [funext h]

theorem total_const (l : List (Fin n)) (k : Nat) :
    total l (fun _ => k) = l.length*k := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    rw [total, ih, List.length_cons, Nat.succ_mul]
    omega

theorem total_add (l : List (Fin n)) (v w : Fin n → Nat) :
    total l (fun x => v x + w x) = total l v + total l w := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [total, ih]; omega

theorem total_le (l : List (Fin n)) {v w : Fin n → Nat}
    (h : ∀ x, v x ≤ w x) : total l v ≤ total l w := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih => exact Nat.add_le_add (h x) ih

theorem total_lt (l : List (Fin n)) {v w : Fin n → Nat}
    (h : ∀ x, v x ≤ w x) (a : Fin n) (ha : a ∈ l) (hlt : v a < w a) :
    total l v < total l w := by
  induction l with
  | nil => simp at ha
  | cons x l ih =>
    simp only [total]
    rcases List.mem_cons.mp ha with he | hm
    · subst a
      have := total_le l h
      omega
    · have := ih hm
      have := h x
      omega

private theorem single_total (l : List (Fin n)) (nd : l.Nodup)
    (a : Fin n) (w : Nat) :
    total l (fun x => if x = a then w else 0) = if a ∈ l then w else 0 := by
  induction l with
  | nil => simp [total]
  | cons x l ih =>
    obtain ⟨hx,nd'⟩ := List.nodup_cons.mp nd
    rw [total, ih nd']
    by_cases he : x = a
    · subst x
      simp [hx]
    · simp [he, Ne.symm he]

def tally (l : List (Fin n)) (s : Nat → Fin n → Prop) (w : Fin n → Nat)
    (t : Nat) := total l (fun x => count s t x * w x)

theorem tally_zero (l : List (Fin n)) (s : Nat → Fin n → Prop)
    (w : Fin n → Nat) : tally l s w 0 = 0 := by
  simp [tally, count, total_const]

theorem tally_one (l : List (Fin n)) (s : Nat → Fin n → Prop) (t : Nat) :
    tally l s (fun _ => 1) t = total l (count s t) := by
  simp [tally]

theorem tally_step (l : List (Fin n)) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (s : Nat → Fin n → Prop) (w : Fin n → Nat) (t : Nat)
    (a b : Fin n) (hne : a ≠ b) (pair : ∀ x, s t x ↔ x = a ∨ x = b) :
    tally l s w (t+1) = tally l s w t + (w a + w b) := by
  have e : (fun x => count s (t+1) x * w x) =
      (fun x => count s t x * w x +
        ((if x = a then w a else 0) + (if x = b then w b else 0))) := by
    funext x
    by_cases ha : x = a
    · subst x
      simp [count, pair, hne, Nat.add_mul]
    by_cases hb : x = b
    · subst x
      simp [count, pair, ha, Nat.add_mul]
    simp [count, pair, ha, hb]
  unfold tally
  rw [e, total_add, total_add, single_total l nd a, single_total l nd b,
    if_pos (full a), if_pos (full b)]

theorem count_step (l : List (Fin n)) (nd : l.Nodup) (full : ∀ x, x ∈ l)
    (s : Nat → Fin n → Prop) (t : Nat) (h : Two (s t)) :
    total l (count s (t+1)) = total l (count s t) + 2 := by
  obtain ⟨a,b,hne,pair⟩ := h
  have e := tally_step l nd full s (fun _ => 1) t a b hne pair
  rw [tally_one, tally_one] at e
  exact e

end
end Timed


/-!
Necessity from the schedule metrics. Each team plays once by the end
of the first block and twice by the end of the second. Give each team
weight one if its debut slot plus one is odd, and zero otherwise.
The first block contributes an even weight. In the second block each
game has weight exactly one, so the block length is even.
-/
namespace Timed
noncomputable section
open scoped Classical

variable {n : Nat} {s : Nat → Fin n → Prop}

theorem enough (hn : 4 ≤ n) (he : n%2 = 0) : n ≤ games n := by
  have h := Nat.mul_le_mul_right (n/2) (show 2 ≤ n-1 by omega)
  unfold games
  omega

private theorem equal_counts (l : List (Fin n)) (nd : l.Nodup)
    (full : ∀ x, x ∈ l) (len : l.length = n) (hp : Optimal s)
    (t c : Nat) (ht : t ≤ games n) (htc : 2*t = n*c) :
    ∀ x, count s t x = c := by
  have all : ∀ u, u ≤ t → total l (count s u) = 2*u := by
    intro u
    induction u with
    | zero => intro; simp [count, total_const]
    | succ u ih =>
      intro hu
      rw [count_step l nd full s u (hp.season.1 u (by omega)), ih (by omega)]
      omega
  have eq : total l (count s t) = total l (fun _ => c) := by
    rw [all t (Nat.le_refl t), total_const, len, htc]
  intro x
  by_cases hlo : count s t x < c
  · have h : ∀ y, count s t y ≤ c := by
      intro y
      have := hp.gap t ht y x
      omega
    exact False.elim ((Nat.ne_of_lt (total_lt l (v := count s t) (w := fun _ => c)
      h x (full x) hlo)) eq)
  by_cases hhi : c < count s t x
  · have h : ∀ y, c ≤ count s t y := by
      intro y
      have := hp.gap t ht x y
      omega
    exact False.elim ((Nat.ne_of_lt (total_lt l (v := fun _ => c) (w := count s t)
      h x (full x) hhi)) eq.symm)
  omega

private theorem debut {k t : Nat} (one : ∀ x, count s k x = 1)
    (ht : t < k) (x : Fin n) (hx : s t x) : last s k x = t+1 := by
  have step : count s (t+1) x = count s t x + 1 := by rw [count, if_pos hx]
  have hle : t+1 ≤ k := ht
  have hm := count_mono s x hle
  have e := one x
  rw [last_same s x hle (by omega), last, if_pos hx]

private theorem source {k t : Nat} (one : ∀ x, count s k x = 1)
    (two : ∀ x, count s (k+k) x = 2)
    (ht : k ≤ t) (hu : t < k+k) (x : Fin n) (hx : s t x) :
    last s t x = last s k x := by
  have step : count s (t+1) x = count s t x + 1 := by rw [count, if_pos hx]
  have h1 := count_mono s x ht
  have h2 := count_mono s x (show t+1 ≤ k+k from hu)
  have e1 := one x
  have e2 := two x
  exact last_same s x ht (by omega)

private theorem opposite {k t : Nat} (hp : Optimal s) (limit : k+k ≤ games n)
    (one : ∀ x, count s k x = 1) (two : ∀ x, count s (k+k) x = 2)
    (ht : k ≤ t) (hu : t < k+k) (a b : Fin n) (hne : a ≠ b)
    (ha : s t a) (hb : s t b) : last s k a % 2 + last s k b % 2 = 1 := by
  have hg : t < games n := by omega
  have da := hp.rests t hg a b hne ha hb
  have db := hp.rests t hg b a (Ne.symm hne) hb ha
  unfold rest at da db
  have ea := source one two ht hu a ha
  have eb := source one two ht hu b hb
  obtain ⟨u,hu',hau,lau⟩ := last_witness s a k (by rw [one]; omega)
  obtain ⟨v,hv',hbv,lbv⟩ := last_witness s b k (by rw [one]; omega)
  have diff : u ≠ v := by
    intro e
    subst v
    obtain ⟨w,_,_,_,uniq⟩ := hp.season.2 a b hne
    have e1 := uniq t hg ha hb
    have e2 := uniq u (by omega) hau hbv
    omega
  omega

theorem necessity (hn : 4 ≤ n) (he : n%2 = 0) (hp : Optimal s) : 4 ∣ n := by
  let k := n/2
  have nk : k+k = n := by omega
  have limit : k+k ≤ games n := by rw [nk]; exact enough hn he
  obtain ⟨l,nd,full,len⟩ := players n
  have one := equal_counts l nd full len hp k 1 (by omega) (by omega)
  have two := equal_counts l nd full len hp (k+k) 2 limit (by omega)
  let w := fun x : Fin n => last s k x % 2
  have first : ∀ t, t ≤ k → tally l s w t % 2 = 0 := by
    intro t
    induction t with
    | zero => intro; rw [tally_zero]
    | succ t ih =>
      intro ht
      obtain ⟨a,b,hne,pair⟩ := hp.season.1 t (by omega)
      have ha := debut one (show t < k from ht) a ((pair a).mpr (Or.inl rfl))
      have hb := debut one (show t < k from ht) b ((pair b).mpr (Or.inr rfl))
      have e : w a = w b := by unfold w; rw [ha,hb]
      have prev := ih (by omega)
      rw [tally_step l nd full s w t a b hne pair]
      omega
  have second : ∀ t, t ≤ k → tally l s w (k+t) = tally l s w k + t := by
    intro t
    induction t with
    | zero => intro; rfl
    | succ t ih =>
      intro ht
      obtain ⟨a,b,hne,pair⟩ := hp.season.1 (k+t) (by omega)
      have e : w a + w b = 1 := opposite hp limit one two (Nat.le_add_right _ _)
        (by omega) a b hne ((pair a).mpr (Or.inl rfl)) ((pair b).mpr (Or.inr rfl))
      change tally l s w (k+t+1) = tally l s w k + (t+1)
      rw [tally_step l nd full s w (k+t) a b hne pair, e, ih (by omega), Nat.add_assoc]
  have twice : tally l s w (k+k) = tally l s w k + tally l s w k := by
    unfold tally
    rw [← total_add]
    apply total_eq
    intro x
    rw [two,one,Nat.one_mul,Nat.two_mul]
  have h1 := first k (Nat.le_refl k)
  have h2 := second k (Nat.le_refl k)
  exact Nat.dvd_of_mod_eq_zero (by omega)

end
end Timed


/-!
From game positions to actual time slots. The positions determine the
entire schedule, including a cyclic continuation. The proof of Optimal
uses no condition connecting the final round to the first one.
-/
namespace Timed
noncomputable section
open scoped Classical

variable {n : Nat} {f : Nat → Fin n → Fin n} {pos : Nat → Fin n → Nat}

theorem slot_first (pos : Nat → Fin n → Nat) {i : Nat} (hi : i < n-1) (x : Fin n) :
    slot pos i x = i*(n/2) + pos i x := by
  rw [slot, Nat.mod_eq_of_lt hi]

private theorem decompose (hn : 4 ≤ n) (t : Nat) :
    ∃ i j, j < n/2 ∧ t = i*(n/2)+j := by
  refine ⟨t/(n/2),t%(n/2), Nat.mod_lt _ (by omega), ?_⟩
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem earlier {i j k u : Nat} (hi : i < j) (hu : u < k) :
    i*k + u < j*k := by
  have h := Nat.mul_le_mul_right k hi
  change (i+1)*k ≤ j*k at h
  rw [Nat.succ_mul] at h
  omega

private theorem same_block {i j k u v : Nat} (hu : u < k) (hv : v < k)
    (he : i*k+u = j*k+v) : i = j := by
  by_cases h : i < j
  · have := earlier h hu
    omega
  by_cases h' : j < i
  · have := earlier h' hv
    omega
  omega

private theorem in_season {i j : Nat} (ht : i*(n/2)+j < games n) : i < n-1 := by
  by_cases hi : i < n-1
  · exact hi
  have := Nat.mul_le_mul_right (n/2) (show n-1 ≤ i by omega)
  unfold games at ht
  omega

theorem play_at (hn : 4 ≤ n) (hp : Linear f pos) (i : Nat) {j : Nat}
    (hj : j < n/2) (x : Fin n) :
    play pos (i*(n/2)+j) x ↔ pos (i%(n-1)) x = j := by
  constructor
  · rintro ⟨r,h⟩
    unfold slot at h
    have he := same_block (hp.1 _ (Nat.mod_lt r (by omega)) x) hj h
    subst r
    omega
  · intro h
    exact ⟨i, by rw [slot,h]⟩

private theorem part_count (hn : 4 ≤ n) (hp : Linear f pos) (i : Nat)
    (x : Fin n) (h : count (play pos) (i*(n/2)) x = i) (j : Nat) (hj : j ≤ n/2) :
    count (play pos) (i*(n/2)+j) x =
      if pos (i%(n-1)) x < j then i+1 else i := by
  induction j with
  | zero => simp [h]
  | succ j ih =>
    change count (play pos) (i*(n/2)+j+1) x = _
    rw [count, ih (by omega)]
    by_cases e : play pos (i*(n/2)+j) x
    · rw [if_pos e]
      have := (play_at hn hp i (show j < n/2 from hj) x).mp e
      split <;> split <;> omega
    · rw [if_neg e]
      have : pos (i%(n-1)) x ≠ j :=
        fun he => e ((play_at hn hp i (show j < n/2 from hj) x).mpr he)
      split <;> split <;> omega

theorem round_count (hn : 4 ≤ n) (hp : Linear f pos) (i : Nat) (x : Fin n) :
    count (play pos) (i*(n/2)) x = i := by
  induction i with
  | zero => simp [count]
  | succ i ih =>
    rw [Nat.succ_mul, part_count hn hp i x ih (n/2) (Nat.le_refl _),
      if_pos (hp.1 _ (Nat.mod_lt _ (by omega)) x)]

theorem count_slot (hn : 4 ≤ n) (hp : Linear f pos) (i : Nat) (x : Fin n) :
    count (play pos) (slot pos i x) x = i := by
  have h := hp.1 _ (Nat.mod_lt i (by omega)) x
  rw [slot, part_count hn hp i x (round_count hn hp i x) _ (Nat.le_of_lt h),
    if_neg (Nat.lt_irrefl _)]

theorem gap (hn : 4 ≤ n) (hp : Linear f pos) (t : Nat) (x y : Fin n) :
    count (play pos) t x ≤ count (play pos) t y + 1 := by
  obtain ⟨i,j,hj,rfl⟩ := decompose hn t
  have h := Nat.le_of_lt hj
  rw [part_count hn hp i x (round_count hn hp i x) j h,
      part_count hn hp i y (round_count hn hp i y) j h]
  split <;> split <;> omega

theorem prev (hn : 4 ≤ n) (hp : Linear f pos) (i : Nat) (x : Fin n) :
    last (play pos) (slot pos (i+1) x) x = slot pos i x + 1 := by
  have h : slot pos i x + 1 ≤ slot pos (i+1) x := by
    have b := earlier (show i < i+1 by omega) (hp.1 _ (Nat.mod_lt i (by omega)) x)
    unfold slot
    omega
  have e : count (play pos) (slot pos (i+1) x) x =
      count (play pos) (slot pos i x + 1) x := by
    rw [count_slot hn hp, count, if_pos (show play pos (slot pos i x) x from ⟨i,rfl⟩),
      count_slot hn hp]
  rw [last_same _ _ h e, last, if_pos (show play pos (slot pos i x) x from ⟨i,rfl⟩)]

private theorem any_pair (hn : 4 ≤ n) (hf : Factorization f)
    (hp : Linear f pos) {t : Nat} (h : ∃ x, play pos t x) : Two (play pos t) := by
  obtain ⟨x,i,rfl⟩ := h
  have hi : i%(n-1) < n-1 := Nat.mod_lt _ (by omega)
  refine ⟨x, f (i%(n-1)) x, Ne.symm (hf.1 _ hi x).2, ?_⟩
  intro z
  rw [slot, play_at hn hp i (hp.1 _ hi x) z, eq_comm, hp.2.1 _ hi x z]
  exact or_congr eq_comm eq_comm

/- A missing time slot would force a deficit in the final appearance
count, because each occupied slot contains exactly two players. -/
theorem two_players (hn : 4 ≤ n) (he : n%2 = 0) (hf : Factorization f)
    (hp : Linear f pos) (t : Nat) (ht : t < games n) : Two (play pos t) := by
  apply any_pair hn hf hp
  by_cases yes : ∃ x, play pos t x
  · exact yes
  obtain ⟨l,nd,full,len⟩ := players n
  have deficit : ∀ u, total l (count (play pos) u) +
      (if t < u then 1 else 0) ≤ 2*u := by
    intro u
    induction u with
    | zero => simp [count, total_const]
    | succ u ih =>
      by_cases h : ∃ x, play pos u x
      · have ne : t ≠ u := fun e => yes (e.symm ▸ h)
        rw [count_step l nd full _ u (any_pair hn hf hp h)]
        split at ih <;> split <;> omega
      · have e : count (play pos) (u+1) = count (play pos) u := by
          funext x
          have hno : ¬ play pos u x := fun hx => h ⟨x,hx⟩
          rw [count, if_neg hno, Nat.add_zero]
        rw [e]
        split at ih <;> split <;> omega
  have h := deficit (games n)
  rw [if_pos ht] at h
  have e : count (play pos) (games n) = (fun _ => n-1) :=
    funext (round_count hn hp (n-1))
  rw [e, total_const, len] at h
  have eq : 2 * games n = n*(n-1) := by
    rw [games, Nat.mul_comm (n-1) (n/2), ← Nat.mul_assoc,
      show 2*(n/2) = n by omega]
  omega

theorem season (hn : 4 ≤ n) (he : n%2 = 0) (hf : Factorization f)
    (hp : Linear f pos) : Season (play pos) := by
  refine ⟨two_players hn he hf hp, ?_⟩
  intro x y hxy
  obtain ⟨i,hi,heq,uniq⟩ := hf.2 x y hxy
  have hpos := (hp.2.1 i hi x y).mpr (Or.inr heq)
  refine ⟨slot pos i x, ?_, ⟨i,rfl⟩, ⟨i,?_⟩, ?_⟩
  · rw [slot_first pos hi]
    exact earlier hi (hp.1 i hi x)
  · rw [slot_first pos hi, slot_first pos hi, hpos]
  · intro t ht hx hy
    obtain ⟨j,k,hk,rfl⟩ := decompose hn t
    have hj := in_season ht
    rw [play_at hn hp j hk, Nat.mod_eq_of_lt hj] at hx hy
    have hm := ((hp.2.1 j hj x y).mp (hx.trans hy.symm)).resolve_left hxy
    have ji := uniq j hj hm
    subst j
    rw [slot_first pos hi,hx]

end
end Timed


/-!
Previous game times and rest differences. We prove the linear result
first. The closing adjacency is needed only for repetition.
-/
namespace Timed
noncomputable section
open scoped Classical

variable {n : Nat} {f : Nat → Fin n → Fin n} {pos : Nat → Fin n → Nat}

theorem rest_slot (hn : 4 ≤ n) (hp : Linear f pos) {i : Nat}
    (hi : i+1 < n-1) (x : Fin n) :
    rest (play pos) (slot pos (i+1) x) x =
      n/2 + pos (i+1) x - (pos i x + 1) := by
  rw [rest, prev hn hp, slot_first pos hi,
    slot_first pos (show i < n-1 by omega), Nat.succ_mul]
  omega

private theorem exact_next (hn : 4 ≤ n) (hp : Linear f pos) (i j : Nat)
    (hj : j < n/2) (ha : ∀ x, Consecutive (pos (i%(n-1)) x)
      (pos (i%(n-1)) (f ((i+1)%(n-1)) x)))
    (x y : Fin n) (hne : x ≠ y) (hx : play pos ((i+1)*(n/2)+j) x)
    (hy : play pos ((i+1)*(n/2)+j) y) :
    Consecutive (rest (play pos) ((i+1)*(n/2)+j) x)
      (rest (play pos) ((i+1)*(n/2)+j) y) := by
  have ax := (play_at hn hp (i+1) hj x).mp hx
  have ay := (play_at hn hp (i+1) hj y).mp hy
  have xy := ((hp.2.1 _ (Nat.mod_lt (i+1) (by omega)) x y).mp
    (ax.trans ay.symm)).resolve_left hne
  have h := ha x
  rw [xy] at h
  have px := prev hn hp i x
  have py := prev hn hp i y
  unfold slot at px py
  rw [ax] at px
  rw [ay] at py
  have lx := last_le (play pos) ((i+1)*(n/2)+j) x
  have ly := last_le (play pos) ((i+1)*(n/2)+j) y
  unfold rest
  unfold Consecutive at h ⊢
  omega

theorem linear_exact (hn : 4 ≤ n) (hp : Linear f pos) (t : Nat)
    (lo : n/2 ≤ t) (hi : t < games n)
    (x y : Fin n) (hne : x ≠ y) (hx : play pos t x) (hy : play pos t y) :
    Consecutive (rest (play pos) t x) (rest (play pos) t y) := by
  obtain ⟨i,j,hj,rfl⟩ := decompose hn t
  cases i with
  | zero => rw [Nat.zero_mul] at lo; omega
  | succ i =>
    have h := in_season hi
    apply exact_next hn hp i j hj _ x y hne hx hy
    rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (show i < n-1 by omega)]
    exact hp.2.2 i h

theorem debut_rest (hn : 4 ≤ n) (hp : Linear f pos) {t : Nat} (ht : t < n/2)
    {x : Fin n} (hx : play pos t x) : rest (play pos) t x = t := by
  have p : play pos (0*(n/2)+t) x := by simpa using hx
  have a := (play_at hn hp 0 ht x).mp p
  have e : slot pos 0 x = t := by rw [slot, a, Nat.zero_mul, Nat.zero_add]
  have h := count_slot hn hp 0 x
  rw [e] at h
  have same : last (play pos) t x = last (play pos) 0 x :=
    last_same _ _ (Nat.zero_le t) (by rw [h, count])
  rw [rest, same, last, Nat.sub_zero]

theorem linear_optimal (hn : 4 ≤ n) (he : n%2 = 0)
    (hf : Factorization f) (hp : Linear f pos) : Optimal (play pos) := by
  have hs := season hn he hf hp
  have lim := enough hn he
  refine ⟨hs, fun t _ => gap hn hp t, ?_, ?_, ?_⟩
  · intro t ht x y hne hx hy
    by_cases h : t < n/2
    · rw [debut_rest hn hp h hx, debut_rest hn hp h hy]
      omega
    · have e := linear_exact hn hp t (by omega) ht x y hne hx hy
      unfold Consecutive at e
      omega
  · obtain ⟨x,_,_,p⟩ := hs.1 0 (by omega)
    obtain ⟨y,_,_,q⟩ := hs.1 1 (by omega)
    have hx := (p x).mpr (Or.inl rfl)
    have hy := (q y).mpr (Or.inl rfl)
    have hno : ¬ play pos 0 y := by
      intro ha
      have e0 := (play_at hn hp 0 (show 0 < n/2 by omega) y).mp (by simpa using ha)
      have e1 := (play_at hn hp 0 (show 1 < n/2 by omega) y).mp (by simpa using hy)
      omega
    exact ⟨1, by omega, x, y, by simp [count,hx,hno]⟩
  · have ht : n/2 < games n := by omega
    obtain ⟨x,y,hne,p⟩ := hs.1 (n/2) ht
    have hx := (p x).mpr (Or.inl rfl)
    have hy := (p y).mpr (Or.inr rfl)
    exact ⟨n/2, ht, x, y, hne, hx, hy, linear_exact hn hp _ (Nat.le_refl _)
      ht x y hne hx hy⟩

theorem Indexed.linear (hp : Indexed f pos) : Linear f pos := by
  refine ⟨hp.1,hp.2.1,?_⟩
  intro i hi x
  have h := hp.2.2 i (by omega) x
  dsimp only at h
  rw [if_neg (show i+1 ≠ n-1 by omega)] at h
  exact h

private theorem slot_period (pos : Nat → Fin n → Nat) (i : Nat) (x : Fin n) :
    slot pos (i+(n-1)) x = slot pos i x + games n := by
  rw [slot, slot, Nat.add_mod_right, Nat.add_mul, games]
  omega

theorem play_period (_hn : 4 ≤ n) (hp : Linear f pos) (t : Nat) (x : Fin n) :
    play pos (t + games n) x ↔ play pos t x := by
  constructor
  · rintro ⟨i,h⟩
    have hi : n-1 ≤ i := by
      by_cases h' : i < n-1
      · have hlt : slot pos i x < games n := by
          rw [slot_first pos h']
          exact earlier h' (hp.1 i h' x)
        omega
      omega
    have e := slot_period pos (i-(n-1)) x
    rw [Nat.sub_add_cancel hi] at e
    exact ⟨i-(n-1), by omega⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i+(n-1), slot_period pos i x⟩

private theorem cyclic_next (hn : 4 ≤ n) (i : Nat) :
    (i+1)%(n-1) = if i%(n-1)+1 = n-1 then 0 else i%(n-1)+1 := by
  have h : i%(n-1) < n-1 := Nat.mod_lt _ (by omega)
  rw [← Nat.mod_add_mod i (n-1) 1]
  split
  · rename_i he
    rw [he, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem repeats (hn : 4 ≤ n) (hp : Indexed f pos) : Repeats (play pos) := by
  refine ⟨play_period hn hp.linear, gap hn hp.linear, ?_⟩
  intro t ht x y hne hx hy
  obtain ⟨i,j,hj,rfl⟩ := decompose hn t
  cases i with
  | zero => rw [Nat.zero_mul] at ht; omega
  | succ i =>
    apply exact_next hn hp.linear i j hj _ x y hne hx hy
    rw [cyclic_next hn i]
    exact hp.2.2 _ (Nat.mod_lt i (by omega))

theorem sufficiency (hn : 4 ≤ n) (he : n%2 = 0)
    (hf : Doubling.Good n f) (hp : Indexed f pos) :
    ∃ s : Nat → Fin n → Prop, Optimal s ∧ Repeats s :=
  ⟨play pos, linear_optimal hn he ⟨hf.1,hf.2.1⟩ hp.linear, repeats hn hp⟩

end
end Timed


/-! Finite integer sums used for the rest-advantage signs. -/
namespace FourCycles.Float

def total {A : Type} (xs : List A) (f : A → Int) : Int := (xs.map f).sum

def nz {A : Type} (xs : List A) (f : A → Int) : Nat :=
  (xs.filter (fun a => decide (f a ≠ 0))).length

variable {A : Type}

@[simp] theorem total_nil (f : A → Int) : total [] f = 0 := by
  simp [total]

@[simp] theorem total_cons (x : A) (xs : List A) (f : A → Int) :
    total (x :: xs) f = f x + total xs f := by
  simp [total]

theorem total_congr (xs : List A) {f g : A → Int} (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    rw [total_cons, total_cons, h a (by simp), ih (by
      intro x hx
      exact h x (by simp [hx]))]

theorem total_zero (xs : List A) (f : A → Int) (h : ∀ x ∈ xs, f x = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    rw [total_cons, h a (by simp), ih (by
      intro x hx
      exact h x (by simp [hx]))]
    <;> simp

theorem total_add (xs : List A) (f g : A → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    simp only [total_cons, ih]
    omega

theorem total_sub (xs : List A) (f g : A → Int) :
    total xs (fun x => f x - g x) = total xs f - total xs g := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    simp only [total_cons, ih]
    omega

theorem total_mul (xs : List A) (k : Int) (f : A → Int) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp
  | cons a tail ih => simp only [total_cons, ih, Int.mul_add]

theorem total_mul_right (xs : List A) (f : A → Int) (k : Int) :
    total xs (fun x => f x * k) = total xs f * k := by
  induction xs with
  | nil => simp
  | cons a tail ih => simp only [total_cons, ih, Int.add_mul]

/-- Delete a single element, with the induced identities on sums and counts. -/
theorem split_off (xs : List A) (x : A) (hd : xs.Nodup) (hx : x ∈ xs) :
    ∃ ys : List A, ys.Nodup ∧ x ∉ ys ∧
      (∀ y, y ∈ xs ↔ y = x ∨ y ∈ ys) ∧ ys.length + 1 = xs.length ∧
      ∀ f : A → Int, total xs f = f x + total ys f := by
  induction xs with
  | nil => simp at hx
  | cons a tail ih =>
    obtain ⟨ha, hds⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp hx with h | h
    · subst a
      exact ⟨tail, hds, ha, fun y => List.mem_cons, rfl, fun f => total_cons x tail f⟩
    · obtain ⟨ys, hy, hxy, hm, hlen, hs⟩ := ih hds h
      have hne : x ≠ a := fun e => ha (e ▸ h)
      have hay : a ∉ ys := fun hh => ha ((hm a).mpr (Or.inr hh))
      refine ⟨a :: ys, List.nodup_cons.mpr ⟨hay, hy⟩, ?_, ?_, ?_, ?_⟩
      · simp [hne, hxy]
      · intro y
        rw [List.mem_cons, hm y, List.mem_cons]
        exact or_left_comm
      · simp [hlen]
      · intro f
        rw [total_cons, hs f, total_cons]
        omega

end FourCycles.Float


/-!
An elementary null-vector lemma over the integers. A pivot row eliminates
a column by cross multiplication. Scaling the surviving coordinates by
the pivot avoids division and keeps the witness integral.
-/
namespace FourCycles.Float

theorem kernel_lt {R C : Type} [DecidableEq R] [DecidableEq C]
    (rs : List R) (cs : List C) (M : R → C → Int)
    (hr : rs.Nodup) (hc : cs.Nodup) (hlt : rs.length < cs.length) :
    ∃ v : C → Int, (∃ c ∈ cs, v c ≠ 0) ∧
      ∀ r ∈ rs, total cs (fun c => M r c * v c) = 0 := by
  induction rs generalizing cs M with
  | nil =>
    cases cs with
    | nil => simp at hlt
    | cons c cs => exact ⟨fun _ => 1, ⟨c, by simp, by simp⟩, by simp⟩
  | cons r rs ih =>
    have ht := (List.nodup_cons.mp hr).2
    simp only [List.length_cons] at hlt
    by_cases pivot : ∃ a ∈ cs, M r a ≠ 0
    · obtain ⟨a,ha,hp⟩ := pivot
      obtain ⟨us,hu,hau,hm,hlen,hs⟩ := split_off cs a hc ha
      let B := fun (s : R) (c : C) => M r a * M s c - M s a * M r c
      obtain ⟨w,⟨j,hj,hj'⟩,hw⟩ := ih us B ht hu (by omega)
      let T := fun s => total us (fun c => M s c * w c)
      let v := fun c => if c = a then -(T r) else M r a * w c
      have hv (c : C) (hc' : c ∈ us) : v c = M r a * w c := by
        have hne : c ≠ a := fun e => hau (e ▸ hc')
        simp [v,hne]
      refine ⟨v, ⟨j,(hm j).mpr (Or.inr hj), ?_⟩, ?_⟩
      · rw [hv j hj]
        exact Int.mul_ne_zero hp hj'
      intro s h
      have eq : M r a * T s - M s a * T r = 0 := by
        rcases List.mem_cons.mp h with h' | h'
        · subst s
          omega
        · dsimp [T]
          rw [← total_mul, ← total_mul, ← total_sub]
          refine Eq.trans (total_congr us (g := fun c => B s c * w c) ?_) (hw s h')
          intro c _
          dsimp [B]
          rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
      have aux : total us (fun c => M s c * v c) = M r a * T s := by
        dsimp [T]
        rw [← total_mul]
        apply total_congr
        intro c hcu
        rw [hv c hcu, ← Int.mul_assoc, Int.mul_comm (M s c), Int.mul_assoc]
      rw [hs, aux, show v a = -(T r) by simp [v], Int.mul_neg]
      omega
    · obtain ⟨v,hv,hw⟩ := ih cs M ht hc (by omega)
      refine ⟨v,hv,?_⟩
      intro s h
      rcases List.mem_cons.mp h with e | e
      · subst s
        apply total_zero
        intro c h
        have h0 : M r c = 0 := by
          by_cases hne : M r c = 0
          · exact hne
          · exact False.elim (pivot ⟨c,h,hne⟩)
        rw [h0,Int.zero_mul]
      · exact hw s e

end FourCycles.Float


/-! Rank estimate for the constrained rows. Requires FloatDefs and Kernel. -/
namespace FourCycles.Float

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

variable {A R C : Type}

private theorem transpose_sum (rs : List R) (cs : List C) (f : R → C → Int) :
    total rs (fun r => total cs (f r)) =
    total cs (fun c => total rs (fun r => f r c)) := by
  induction rs with
  | nil =>
    rw [total_nil]
    exact (total_zero cs _ (fun c _ => total_nil _)).symm
  | cons r tail ih =>
    rw [total_cons, ih]
    simp only [total_cons, total_add]

theorem count_sum (xs : List A) (f : A → Int) :
    (nz xs f : Int) = total xs (fun x => if f x = 0 then 0 else 1) := by
  induction xs with
  | nil => simp [nz]
  | cons a tail ih =>
    by_cases h : f a = 0
    · simp [nz, List.filter, h] at ih ⊢
      exact ih
    · simp [nz, List.filter, h] at ih ⊢
      omega

private theorem count_zero (xs : List A) (f : A → Int) (h : nz xs f = 0) :
    ∀ x ∈ xs, f x = 0 := by
  intro x hx
  by_cases hn : f x = 0
  · exact hn
  have hz : x ∈ xs.filter (fun a => decide (f a ≠ 0)) :=
    List.mem_filter.mpr ⟨hx, by simp [hn]⟩
  unfold nz at h
  have he : xs.filter (fun a => decide (f a ≠ 0)) = [] := by simpa using h
  rw [he] at hz
  simp at hz

private theorem sum_four (xs : List A) : total xs (fun _ => 4) = 4 * (xs.length : Int) := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    rw [total_cons, ih, List.length_cons]
    omega

private def heavy (rs : List R) (w : R → Nat) : List R :=
  rs.filter (fun r => decide (4 ≤ w r))

private theorem heavy_count (rs : List R) (w : R → Nat) :
    4 * ((heavy rs w).length : Int) ≤ total rs (fun r => (w r : Int)) ∧
    (4 * ((heavy rs w).length : Int) = total rs (fun r => (w r : Int)) →
      ∀ r ∈ rs, w r < 4 → w r = 0) := by
  induction rs with
  | nil => simp [heavy]
  | cons a tail ih =>
    have hb := ih.1
    by_cases h : 4 ≤ w a
    · have hh : heavy (a::tail) w = a :: heavy tail w := by
        simp [heavy, List.filter, h]
      rw [hh, List.length_cons, total_cons]
      refine ⟨by omega, ?_⟩
      intro he r hr hw
      rcases List.mem_cons.mp hr with e | ht
      · subst r
        omega
      · exact ih.2 (by omega) r ht hw
    · have hh : heavy (a::tail) w = heavy tail w := by
        simp [heavy, List.filter, h]
      rw [hh, total_cons]
      refine ⟨by omega, ?_⟩
      intro he r hr hw
      rcases List.mem_cons.mp hr with e | ht
      · subst r
        omega
      · exact ih.2 (by omega) r ht hw

private theorem heavy_sum (rs : List R) (w : R → Nat) (f : R → Int)
    (hz : ∀ r ∈ rs, w r < 4 → f r = 0) :
    total (heavy rs w) f = total rs f := by
  induction rs with
  | nil => simp [heavy]
  | cons a tail ih =>
    have ht := ih (fun r hr => hz r (List.mem_cons_of_mem a hr))
    by_cases h : 4 ≤ w a
    · have hh : heavy (a::tail) w = a :: heavy tail w := by
        simp [heavy, List.filter, h]
      rw [hh, total_cons, total_cons, ht]
    · have hh : heavy (a::tail) w = heavy tail w := by
        simp [heavy, List.filter, h]
      rw [hh, total_cons, hz a (by simp) (by omega), ht, Int.zero_add]

private theorem all_counts (rs : List R) (cs : List C) (M : R → C → Int)
    (four : ∀ c ∈ cs, nz rs (fun r => M r c) = 4) :
    total rs (fun r => (nz cs (M r) : Int)) = 4 * (cs.length : Int) := by
  let f : R → C → Int := fun r c => if M r c = 0 then 0 else 1
  calc
    _ = total rs (fun r => total cs (f r)) :=
      total_congr rs (fun r _ => count_sum cs (M r))
    _ = total cs (fun c => total rs (fun r => f r c)) := transpose_sum rs cs f
    _ = total cs (fun _ => 4) := by
      apply total_congr
      intro c hc
      have hh := count_sum rs (fun r => M r c)
      rw [four c hc] at hh
      exact hh.symm
    _ = _ := sum_four cs

/- Removing one row when equality holds is justified by the sum of all rows. -/
private theorem find_kernel [DecidableEq R] [DecidableEq C]
    (rs : List R) (cs : List C) (M : R → C → Int)
    (hr : rs.Nodup) (hc : cs.Nodup) (hp : 0 < cs.length)
    (le : rs.length ≤ cs.length)
    (sz : rs.length = cs.length → ∀ c ∈ cs, total rs (fun r => M r c) = 0) :
    ∃ v : C → Int, (∃ c ∈ cs, v c ≠ 0) ∧
      ∀ r ∈ rs, total cs (fun c => M r c * v c) = 0 := by
  by_cases h : rs.length < cs.length
  · exact kernel_lt rs cs M hr hc h
  have he : rs.length = cs.length := by omega
  cases rs with
  | nil => simp at he; omega
  | cons a tail =>
    have ht := (List.nodup_cons.mp hr).2
    have hlt : tail.length < cs.length := by rw [List.length_cons] at he; omega
    obtain ⟨v,hv,eqs⟩ := kernel_lt tail cs M ht hc hlt
    have sum : total (a :: tail) (fun r => total cs (fun c => M r c * v c)) = 0 := by
      rw [transpose_sum (a :: tail) cs (fun r c => M r c * v c)]
      apply total_zero
      intro c hcin
      rw [total_mul_right (a :: tail) (fun r => M r c) (v c), sz he c hcin, Int.zero_mul]
    have tz := total_zero tail (fun r => total cs (fun c => M r c * v c)) eqs
    rw [total_cons, tz, Int.add_zero] at sum
    refine ⟨v, hv, ?_⟩
    intro r hr'
    rcases List.mem_cons.mp hr' with e | e
    · subst r
      exact sum
    · exact eqs r e

theorem direction [DecidableEq R] [DecidableEq C]
    (rs : List R) (cs : List C) (M : R → C → Int)
    (hr : rs.Nodup) (hc : cs.Nodup) (hp : 0 < cs.length)
    (four : ∀ c ∈ cs, nz rs (fun r => M r c) = 4)
    (zero : ∀ c ∈ cs, total rs (fun r => M r c) = 0) :
    ∃ v : C → Int, (∃ c ∈ cs, v c ≠ 0) ∧
      ∀ r ∈ rs, 4 ≤ nz cs (M r) → total cs (fun c => M r c * v c) = 0 := by
  let w := fun r => nz cs (M r)
  have hmass : total rs (fun r => (w r : Int)) = 4 * (cs.length : Int) :=
    all_counts rs cs M four
  obtain ⟨hb,he⟩ := heavy_count rs w
  have le : (heavy rs w).length ≤ cs.length := by omega
  have sz : (heavy rs w).length = cs.length →
      ∀ c ∈ cs, total (heavy rs w) (fun r => M r c) = 0 := by
    intro tight c hcin
    have h := he (by omega)
    apply Eq.trans (heavy_sum rs w (fun r => M r c) ?_) (zero c hcin)
    intro r hr' hw
    exact count_zero cs (M r) (h r hr' hw) c hcin
  have hh : (heavy rs w).Nodup := by
    unfold heavy
    exact hr.filter _
  obtain ⟨v,hv,hk⟩ := find_kernel (heavy rs w) cs M hh hc hp le sz
  refine ⟨v,hv,?_⟩
  intro r hr' hw
  have hw' : 4 ≤ w r := hw
  exact hk r (List.mem_filter.mpr ⟨hr', by simp [hw']⟩)

end FourCycles.Float


/-! Integer-only simultaneous motion inside a box. We compare rational
steps by cross multiplication and update the common denominator. -/
namespace FourCycles.Float

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {C : Type}

private theorem trans_ratio {a b c d e f : Int}
    (hb : 0 ≤ b) (hd : 0 < d) (hf : 0 ≤ f)
    (h₁ : a*d ≤ c*b) (h₂ : c*f ≤ e*d) : a*f ≤ e*b := by
  have t₁ := Int.mul_le_mul_of_nonneg_right h₁ hf
  have t₂ := Int.mul_le_mul_of_nonneg_right h₂ hb
  have bound : a*f*d ≤ e*b*d := calc
    a*f*d = a*d*f := by grind
    _ ≤ c*b*f := t₁
    _ = c*f*b := by grind
    _ ≤ e*d*b := t₂
    _ = e*b*d := by grind
  by_cases h : a*f ≤ e*b
  · exact h
  · have h' := Int.mul_lt_mul_of_pos_right (show e*b < a*f by omega) hd
    omega

/-- A minimum among positive numerator/denominator pairs.
A zero denominator represents an unconstrained coordinate. -/
private theorem min_ratio (xs : List C) (P Q : C → Int)
    (bounds : ∀ c ∈ xs, 0 < P c ∧ 0 ≤ Q c)
    (somePos : ∃ c ∈ xs, 0 < Q c) :
    ∃ a ∈ xs, 0 < Q a ∧ ∀ c ∈ xs, P a * Q c ≤ P c * Q a := by
  induction xs with
  | nil => simp at somePos
  | cons x tail ih =>
    have bx := bounds x (by simp)
    have bt : ∀ c ∈ tail, 0 < P c ∧ 0 ≤ Q c :=
      fun c hc => bounds c (List.mem_cons_of_mem x hc)
    by_cases ht : ∃ c ∈ tail, 0 < Q c
    · obtain ⟨a,ha,hq,hmin⟩ := ih bt ht
      by_cases old : P a * Q x ≤ P x * Q a
      · refine ⟨a,List.mem_cons_of_mem x ha,hq,?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with e | e
        · subst c
          exact old
        · exact hmin c e
      · have xq : 0 < Q x := by
          by_cases h : Q x = 0
          · rw [h, Int.mul_zero] at old
            have hpos := Int.mul_pos bx.1 hq
            omega
          · omega
        refine ⟨x, by simp, xq, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with e | e
        · subst c
          exact Int.le_refl _
        · exact trans_ratio bx.2 hq (bt c e).2 (by omega) (hmin c e)
    · obtain ⟨a,ha,hq⟩ := somePos
      have e : a = x := by
        rcases List.mem_cons.mp ha with h | h
        · exact h
        · exact False.elim (ht ⟨a,h,hq⟩)
      subst a
      refine ⟨x,by simp,hq,?_⟩
      intro c hc
      rcases List.mem_cons.mp hc with e | e
      · subst c
        exact Int.le_refl _
      · have hnp : ¬ 0 < Q c := fun h => ht ⟨c,e,h⟩
        have bc := bt c e
        have eq : Q c = 0 := by omega
        rw [eq, Int.mul_zero]
        have pos := Int.mul_pos bc.1 hq
        omega

private def room (D x v : Int) := if 0 ≤ v then D-x else D+x
private def speed (v : Int) := if 0 ≤ v then v else -v

private theorem stay_inside {D x v p q : Int}
    (hx : -D < x ∧ x < D) (hp : 0 < p) (hq : 0 < q)
    (h : p * speed v ≤ room D x v * q) :
    -(q*D) ≤ q*x + p*v ∧ q*x + p*v ≤ q*D := by
  by_cases hv : 0 ≤ v
  · simp [speed, room, hv] at h
    have hv' := Int.mul_le_mul_of_nonneg_left hv (show 0 ≤ p by omega)
    rw [Int.mul_zero] at hv'
    have lo := Int.mul_lt_mul_of_pos_left hx.1 hq
    have eq : (D-x)*q = q*D-q*x := by grind
    have neg : q*(-D) = -(q*D) := by grind
    omega
  · have negV : v ≤ 0 := by omega
    have hv' := Int.mul_le_mul_of_nonneg_left negV (show 0 ≤ p by omega)
    rw [Int.mul_zero] at hv'
    have hi := Int.mul_lt_mul_of_pos_left hx.2 hq
    have eq : (D+x)*q = q*D+q*x := by grind
    have neg : p*(-v) = -(p*v) := by grind
    unfold speed room at h
    rw [if_neg hv, if_neg hv] at h
    omega

private theorem reach_edge (D x v : Int) :
    speed v * x + room D x v * v = speed v * D ∨
    speed v * x + room D x v * v = -(speed v * D) := by
  by_cases hv : 0 ≤ v
  · left
    simp only [speed, room, if_pos hv]
    grind
  · right
    simp only [speed, room, if_neg hv]
    grind

theorem motion (xs : List C) (D : Int) (x v : C → Int)
    (hx : ∀ c ∈ xs, -D < x c ∧ x c < D)
    (hv : ∃ c ∈ xs, v c ≠ 0) :
    ∃ p q : Int, 0 < p ∧ 0 < q ∧
      (∀ c ∈ xs, -(q*D) ≤ q*x c + p*v c ∧ q*x c + p*v c ≤ q*D) ∧
      ∃ c ∈ xs, q*x c + p*v c = q*D ∨ q*x c + p*v c = -(q*D) := by
  let P := fun c => room D (x c) (v c)
  let Q := fun c => speed (v c)
  have bounds : ∀ c ∈ xs, 0 < P c ∧ 0 ≤ Q c := by
    intro c hc
    have bx := hx c hc
    dsimp [P, Q, room, speed]
    (repeat' split) <;> omega
  obtain ⟨b,hb,hn⟩ := hv
  have bq : 0 < Q b := by
    dsimp [Q,speed]
    split <;> omega
  obtain ⟨a,ha,hq,hm⟩ := min_ratio xs P Q bounds ⟨b,hb,bq⟩
  refine ⟨P a, Q a, (bounds a ha).1, hq, ?_, a, ha, reach_edge D (x a) (v a)⟩
  intro c hc
  exact stay_inside (hx c hc) (bounds a ha).1 hq (hm c hc)

end FourCycles.Float


/-! Bound the effect of rounding a row after it ceases to be constrained. -/
namespace FourCycles.Float

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {C : Type}

private theorem total_le (xs : List C) (f g : C → Int)
    (h : ∀ c ∈ xs, f c ≤ g c) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp
  | cons c tail ih =>
    rw [total_cons,total_cons]
    have ha := h c (by simp)
    have hb := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
    omega

private theorem unit_gap (D m x z : Int) (pos : 0 < D)
    (small : -1 ≤ m ∧ m ≤ 1) (box : -D ≤ x ∧ x ≤ D)
    (sign : z = 1 ∨ z = -1) (pin : (x = D → z = 1) ∧ (x = -D → z = -1)) :
    (if m = 0 then 0 else 1) * (-(2*D-1)) ≤ D*(m*z)-m*x ∧
    D*(m*z)-m*x ≤ (if m = 0 then 0 else 1) * (2*D-1) := by
  have casesM : m = 0 ∨ m = -1 ∨ m = 1 := by omega
  rcases casesM with e | e | e <;> rcases sign with ez | ez <;>
    simp [e,ez] at pin ⊢ <;> omega

private theorem unscale (D n : Int) (pos : 0 < D)
    (lo : -(3*(2*D-1)) ≤ D*n) (hi : D*n ≤ 3*(2*D-1)) : -6 < n ∧ n < 6 := by
  constructor
  · by_cases h : n ≤ -6
    · have t := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ D by omega)
      omega
    · omega
  · by_cases h : 6 ≤ n
    · have t := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ D by omega)
      omega
    · omega

/-- At most three nonzero terms remain. Each term can move by strictly
less than twice the common denominator since endpoints stay pinned. -/
theorem light (cs : List C) (m x z : C → Int) (D W : Int) (pos : 0 < D)
    (small : ∀ c ∈ cs, -1 ≤ m c ∧ m c ≤ 1)
    (box : ∀ c ∈ cs, -D ≤ x c ∧ x c ≤ D)
    (sign : ∀ c ∈ cs, z c = 1 ∨ z c = -1)
    (pin : ∀ c ∈ cs, (x c = D → z c = 1) ∧ (x c = -D → z c = -1))
    (few : nz cs m < 4) (eq : D*W + total cs (fun c => m c * x c) = 0) :
    -6 < W + total cs (fun c => m c * z c) ∧ W + total cs (fun c => m c * z c) < 6 := by
  let δ : C → Int := fun c => D*(m c*z c)-m c*x c
  let w : C → Int := fun c => if m c = 0 then 0 else 1
  have lo := total_le cs (fun c => w c * (-(2*D-1))) δ (fun c hc =>
    (unit_gap D (m c) (x c) (z c) pos (small c hc) (box c hc) (sign c hc) (pin c hc)).1)
  have hi := total_le cs δ (fun c => w c * (2*D-1)) (fun c hc =>
    (unit_gap D (m c) (x c) (z c) pos (small c hc) (box c hc) (sign c hc) (pin c hc)).2)
  have hw : total cs w = (nz cs m : Int) := (count_sum cs m).symm
  rw [total_mul_right cs w, hw, Int.mul_neg] at lo
  rw [total_mul_right cs w, hw] at hi
  have bound := Int.mul_le_mul_of_nonneg_right (show (nz cs m : Int) ≤ 3 by omega)
    (show 0 ≤ 2*D-1 by omega)
  have hδ : total cs δ = D*(W + total cs (fun c => m c * z c)) := by
    unfold δ
    rw [total_sub, total_mul, Int.mul_add]
    omega
  apply unscale D _ pos <;> omega

end FourCycles.Float


/-! Iteratively freeze a coordinate. The integer offset W records the
contribution of signs fixed in earlier recursive calls. -/
namespace FourCycles.Float

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {R C : Type}

private theorem distribute (cs : List C) (m x v : C → Int) (p q : Int) :
    total cs (fun c => m c * (q*x c + p*v c)) =
    q*total cs (fun c => m c * x c) + p*total cs (fun c => m c * v c) := by
  rw [← total_mul cs q, ← total_mul cs p, ← total_add]
  apply total_congr
  intro c hc
  grind

/-- Take a step only if no coordinate is already on the boundary.
All heavy rows that were balanced remain balanced. -/
private theorem advance [DecidableEq R] [DecidableEq C]
    (rs : List R) (cs : List C) (M : R → C → Int)
    (hr : rs.Nodup) (hc : cs.Nodup) (hp : 0 < cs.length)
    (four : ∀ c ∈ cs, nz rs (fun r => M r c) = 4)
    (zero : ∀ c ∈ cs, total rs (fun r => M r c) = 0)
    (W : R → Int) (D : Int) (x : C → Int)
    (pos : 0 < D) (box : ∀ c ∈ cs, -D ≤ x c ∧ x c ≤ D) :
    ∃ (E : Int) (y : C → Int), 0 < E ∧
      (∀ c ∈ cs, -E ≤ y c ∧ y c ≤ E) ∧
      (∃ a ∈ cs, y a = E ∨ y a = -E) ∧
      (∀ c ∈ cs, (x c = D → y c = E) ∧ (x c = -D → y c = -E)) ∧
      (∀ r ∈ rs, 4 ≤ nz cs (M r) →
        D*W r + total cs (fun c => M r c * x c) = 0 →
        E*W r + total cs (fun c => M r c * y c) = 0) := by
  by_cases sat : ∃ c ∈ cs, x c = D ∨ x c = -D
  · exact ⟨D,x,pos,box,sat,fun _ _ => ⟨id,id⟩,fun _ _ _ h => h⟩
  have interior : ∀ c ∈ cs, -D < x c ∧ x c < D := by
    intro c hc'
    have h := box c hc'
    have h' : ¬ (x c = D ∨ x c = -D) := fun e => sat ⟨c,hc',e⟩
    omega
  obtain ⟨v,hv,hk⟩ := direction rs cs M hr hc hp four zero
  obtain ⟨p,q,_,hq,inside,edge⟩ := motion cs D x v interior hv
  refine ⟨q*D,fun c => q*x c + p*v c,Int.mul_pos hq pos,inside,edge,?_,?_⟩
  · intro c hcin
    have h := interior c hcin
    omega
  · intro r hrin hw eq
    rw [distribute cs (M r) x v p q, hk r hrin hw, Int.mul_zero, Int.add_zero,
      Int.mul_assoc q D (W r), ← Int.mul_add, eq, Int.mul_zero]

private def Rounded (rs : List R) (cs : List C) (M : R → C → Int)
    (W : R → Int) (D : Int) (x : C → Int) : Prop :=
  ∃ z : C → Int, (∀ c ∈ cs, z c = 1 ∨ z c = -1) ∧
    (∀ c ∈ cs, (x c = D → z c = 1) ∧ (x c = -D → z c = -1)) ∧
    ∀ r ∈ rs, D*W r + total cs (fun c => M r c * x c) = 0 →
      -6 < W r + total cs (fun c => M r c * z c) ∧
      W r + total cs (fun c => M r c * z c) < 6

private theorem rounded_empty (rs : List R) (cs : List C) (M : R → C → Int)
    (W : R → Int) (D : Int) (x : C → Int) (pos : 0 < D)
    (empty : cs.length = 0) : Rounded rs cs M W D x := by
  have he : cs = [] := by simpa using empty
  subst cs
  refine ⟨fun _ => 1,by simp,by simp,?_⟩
  intro r hr eq
  exact light [] (M r) x (fun _ => 1) D (W r) pos (by simp) (by simp)
    (by simp) (by simp) (by simp [nz]) eq

private theorem pinned_sign (y E b : Int) (pos : 0 < E) (sgn : b = 1 ∨ b = -1)
    (expr : y = E*b) : (y = E → b = 1) ∧ (y = -E → b = -1) := by
  rcases sgn with h | h <;> simp [h] at expr ⊢ <;> omega

private theorem freeze_eq (E W m b S : Int)
    (eq : E*W + (m*(E*b) + S) = 0) : E*(W + m*b) + S = 0 := by
  have swap : m*(E*b) = E*(m*b) := by grind
  rw [swap] at eq
  rw [Int.mul_add]
  omega

private theorem round_all [DecidableEq R] [DecidableEq C]
    (rs : List R) (M : R → C → Int) (hr : rs.Nodup) (fuel : Nat) :
    ∀ (cs : List C), cs.length ≤ fuel → cs.Nodup →
      (∀ r ∈ rs, ∀ c ∈ cs, -1 ≤ M r c ∧ M r c ≤ 1) →
      (∀ c ∈ cs, nz rs (fun r => M r c) = 4) →
      (∀ c ∈ cs, total rs (fun r => M r c) = 0) →
      ∀ (W : R → Int) (D : Int) (x : C → Int),
        0 < D → (∀ c ∈ cs, -D ≤ x c ∧ x c ≤ D) → Rounded rs cs M W D x := by
  induction fuel with
  | zero =>
    intro cs hlen hc small four zero W D x pos box
    exact rounded_empty rs cs M W D x pos (by omega)
  | succ n ih =>
    intro cs hlen hc small four zero W D x pos box
    by_cases hp : 0 < cs.length
    · obtain ⟨E,y,hE,hy,⟨a,ha,edge⟩,fixed,kept⟩ :=
        advance rs cs M hr hc hp four zero W D x pos box
      obtain ⟨b,sgn,expr⟩ : ∃ b : Int, (b = 1 ∨ b = -1) ∧ y a = E*b := by
        rcases edge with e | e
        · exact ⟨1,Or.inl rfl,by simp [e]⟩
        · exact ⟨-1,Or.inr rfl,by simp [e]⟩
      obtain ⟨ds,hd,haout,mem,len,sums⟩ := split_off cs a hc ha
      have sub : ∀ c ∈ ds, c ∈ cs := fun c h => (mem c).mpr (Or.inr h)
      have diff : ∀ c ∈ ds, c ≠ a := by
        intro c h e
        subst c
        exact haout h
      let U := fun r => W r + M r a * b
      obtain ⟨z',sign',pin',row'⟩ := ih ds (by omega) hd
        (fun r hr' c h => small r hr' c (sub c h))
        (fun c h => four c (sub c h)) (fun c h => zero c (sub c h))
        U E y hE (fun c h => hy c (sub c h))
      let z : C → Int := fun c => if c = a then b else z' c
      have za : z a = b := by simp [z]
      have zr : ∀ c ∈ ds, z c = z' c := fun c h => if_neg (diff c h)
      have sign : ∀ c ∈ cs, z c = 1 ∨ z c = -1 := by
        intro c h
        rcases (mem c).mp h with e | h'
        · rw [e,za]
          exact sgn
        · rw [zr c h']
          exact sign' c h'
      have pin : ∀ c ∈ cs, (x c = D → z c = 1) ∧ (x c = -D → z c = -1) := by
        intro c h
        have hyz : (y c = E → z c = 1) ∧ (y c = -E → z c = -1) := by
          rcases (mem c).mp h with e | h'
          · rw [e,za]
            exact pinned_sign (y a) E b hE sgn expr
          · rw [zr c h']
            exact pin' c h'
        exact ⟨fun e => hyz.1 ((fixed c h).1 e), fun e => hyz.2 ((fixed c h).2 e)⟩
      refine ⟨z,sign,pin,?_⟩
      intro r hr' eq
      by_cases many : 4 ≤ nz cs (M r)
      · have eqy := kept r hr' many eq
        rw [sums (fun c => M r c * y c), expr] at eqy
        have reduced := row' r hr' (freeze_eq E (W r) (M r a) b _ eqy)
        have onRest : total ds (fun c => M r c * z c) =
            total ds (fun c => M r c * z' c) := by
          apply total_congr
          intro c h
          rw [zr c h]
        rw [sums (fun c => M r c * z c), za, onRest, ← Int.add_assoc]
        exact reduced
      · exact light cs (M r) x z D (W r) pos (small r hr') box sign pin (by omega) eq
    · exact rounded_empty rs cs M W D x pos (by omega)

/-- Signed four-sparse discrepancy with zero column sums.
The bound is strict, so even row sums have absolute value at most four. -/
theorem balance [DecidableEq R] [DecidableEq C]
    (rs : List R) (cs : List C) (M : R → C → Int) (hr : rs.Nodup) (hc : cs.Nodup)
    (small : ∀ r ∈ rs, ∀ c ∈ cs, -1 ≤ M r c ∧ M r c ≤ 1)
    (four : ∀ c ∈ cs, nz rs (fun r => M r c) = 4)
    (zero : ∀ c ∈ cs, total rs (fun r => M r c) = 0) :
    ∃ z : C → Int, (∀ c ∈ cs, z c = 1 ∨ z c = -1) ∧
      ∀ r ∈ rs, -6 < total cs (fun c => M r c * z c) ∧ total cs (fun c => M r c * z c) < 6 := by
  obtain ⟨z,hz,_,row⟩ := round_all rs M hr cs.length cs (Nat.le_refl _) hc
    small four zero (fun _ => 0) 1 (fun _ => 0) (by decide) (by intros; omega)
  refine ⟨z,hz,?_⟩
  intro r h
  have zsum : total cs (fun c => M r c * 0) = 0 := total_zero cs _ (by simp)
  have eq : (1 : Int)*0 + total cs (fun c => M r c * 0) = 0 := by rw [zsum]; decide
  simpa using row r h eq

end FourCycles.Float


/-!
The two adjacent rounds f and g form disjoint squares.  Each square is
encoded by a column: +1 on its first f-pair, -1 on the other, 0 elsewhere.
Arbitrary signs reverse selected blocks without affecting any other block.
-/
namespace FourCycles.Blocks
open FourCycles.Float
set_option maxHeartbeats 1600000

variable {n : Nat}

def HasBlocks (f g : Fin n → Fin n) (cols : List (Fin n → Int)) : Prop :=
  cols.Nodup ∧
  (∀ c ∈ cols, nz (List.finRange n) c = 4 ∧ total (List.finRange n) c = 0 ∧
    ∀ x, -1 ≤ c x ∧ c x ≤ 1) ∧
  (∀ x, nz cols (fun c => c x) = 1) ∧
  ∀ z : (Fin n → Int) → Int, (∀ c ∈ cols, z c = 1 ∨ z c = -1) →
    ∃ pos : Fin n → Nat, (∀ x, pos x < n/2) ∧
      (∀ x y, pos x = pos y ↔ x = y ∨ f x = y) ∧
      (∀ x, (pos (g x) : Int) - pos x = total cols (fun c => c x * z c)) ∧
      (∀ x, pos (g x) = pos x + 1 ∨ pos x = pos (g x) + 1)

private def hit (a : Int) : Int := if a = 0 then 0 else 1

private theorem stepNz {A : Type} (a : A) (xs : List A) (p : A → Int) :
    nz (a :: xs) p = if p a = 0 then nz xs p else nz xs p + 1 := by
  by_cases h : p a = 0 <;> simp [nz, h]

private theorem countHits {A : Type} (xs : List A) (p : A → Int) :
    (nz xs p : Int) = total xs (fun x => hit (p x)) := by
  induction xs with
  | nil => simp [nz]
  | cons a xs ih =>
    rw [stepNz, total_cons, ← ih]
    by_cases h : p a = 0 <;> simp [hit, h] <;> omega

private theorem noHits {A : Type} (xs : List A) (p : A → Int)
    (h : ∀ a ∈ xs, p a = 0) : nz xs p = 0 := by
  have e := countHits xs p
  rw [total_zero xs _ (by intro x hx; simp [h x hx, hit])] at e
  omega

/-! Extract a whole square at once, tracking the effect of removing it
on both support size and signed sums. -/
private structure Removed (f g : Fin n → Fin n) (l r : List (Fin n))
    (w : Fin n → Int) : Prop where
  shorter : r.length + 4 = l.length
  kept : ∀ x, x ∈ r ↔ x ∈ l ∧ w x = 0
  off : ∀ x, x ∉ l → w x = 0
  invariant : ∀ x, w (f x) = w x
  flip : ∀ x, w (g x) = -w x
  pair : ∀ x y, w x ≠ 0 → (w x = w y ↔ x = y ∨ f x = y)
  size : nz l w = 4
  balanced : total l w = 0
  small : ∀ x, -1 ≤ w x ∧ w x ≤ 1
  lift : ∀ d : Fin n → Int, (∀ x, x ∉ r → d x = 0) →
    nz l d = nz r d ∧ total l d = total r d

private theorem peel (f g : Fin n → Fin n)
    (hf : ∀ x, f (f x) = x ∧ f x ≠ x) (hg : ∀ x, g (g x) = x ∧ g x ≠ x)
    (hd : ∀ x, f x ≠ g x) (hc : ∀ x, f (g x) = g (f x))
    (l : List (Fin n)) (nd : l.Nodup)
    (closed : ∀ x ∈ l, f x ∈ l ∧ g x ∈ l) (a : Fin n) (ha : a ∈ l) :
    ∃ r w, r.Nodup ∧ Removed f g l r w := by
  let b := f a
  let c := g a
  let d := f c
  have fa : f a = b := rfl
  have fb : f b = a := (hf a).1
  have fc : f c = d := rfl
  have fd : f d = c := (hf c).1
  have ga : g a = c := rfl
  have gb : g b = d := (hc a).symm
  have gc : g c = a := (hg a).1
  have gd : g d = b := (congrArg g gb.symm).trans (hg b).1
  have ba : b ≠ a := (hf a).2
  have ca : c ≠ a := (hg a).2
  have cb : c ≠ b := Ne.symm (hd a)
  have dc : d ≠ c := (hf c).2
  have db : d ≠ b := fun e => (hg b).2 (gb.trans e)
  have da : d ≠ a := fun e => cb (fd.symm.trans ((congrArg f e).trans fa))
  have hb : b ∈ l := (closed a ha).1
  have hc' : c ∈ l := (closed a ha).2
  have hd' : d ∈ l := (closed c hc').1
  obtain ⟨l₁,n₁,na,m₁,s₁,t₁⟩ := split_off l a nd ha
  obtain ⟨l₂,n₂,nb,m₂,s₂,t₂⟩ := split_off l₁ b n₁ (((m₁ b).mp hb).resolve_left ba)
  have memC := ((m₁ c).mp hc').resolve_left ca
  obtain ⟨l₃,n₃,nc,m₃,s₃,t₃⟩ := split_off l₂ c n₂ (((m₂ c).mp memC).resolve_left cb)
  have memD := ((m₂ d).mp (((m₁ d).mp hd').resolve_left da)).resolve_left db
  obtain ⟨r,nr,ne,m₄,s₄,t₄⟩ := split_off l₃ d n₃ (((m₃ d).mp memD).resolve_left dc)
  have cut (v : Fin n → Int) :
      total l v = v a + (v b + (v c + (v d + total r v))) := by
    rw [t₁, t₂, t₃, t₄]
  have cutNz (v : Fin n → Int) :
      (nz l v : Int) = hit (v a) + (hit (v b) + (hit (v c) + (hit (v d) + nz r v))) := by
    rw [countHits l, cut, countHits r]
  let w : Fin n → Int := fun x =>
    if x = a ∨ x = b then 1 else if x = c ∨ x = d then -1 else 0
  have wa : w a = 1 := by simp [w]
  have wb : w b = 1 := by simp [w]
  have wc : w c = -1 := by simp [w, ca, cb]
  have wd : w d = -1 := by simp [w, da, db]
  have kept (x) : x ∈ r ↔ x ∈ l ∧ w x = 0 := by
    constructor
    · intro hx
      have e₃ := (m₄ x).mpr (Or.inr hx)
      have e₂ := (m₃ x).mpr (Or.inr e₃)
      have e₁ := (m₂ x).mpr (Or.inr e₂)
      have ea : x ≠ a := fun h => na (h ▸ e₁)
      have eb : x ≠ b := fun h => nb (h ▸ e₂)
      have ec : x ≠ c := fun h => nc (h ▸ e₃)
      have ed : x ≠ d := fun h => ne (h ▸ hx)
      exact ⟨(m₁ x).mpr (Or.inr e₁), by simp [w,ea,eb,ec,ed]⟩
    · rintro ⟨hx,hw⟩
      rw [m₁, m₂, m₃, m₄] at hx
      rcases hx with h | h | h | h | h
      · rw [h, wa] at hw; omega
      · rw [h, wb] at hw; omega
      · rw [h, wc] at hw; omega
      · rw [h, wd] at hw; omega
      · exact h
  have zero (x) (hx : x ∈ r) : w x = 0 := ((kept x).mp hx).2
  have fw (x) : w (f x) = w x := by
    by_cases e : x = a ∨ x = b ∨ x = c ∨ x = d
    · rcases e with e | e | e | e
      · rw [e, fa, wb, wa]
      · rw [e, fb, wa, wb]
      · rw [e, fc, wd, wc]
      · rw [e, fd, wc, wd]
    · have inv : ∀ y, f x = y → x = f y :=
        fun y h => (hf x).1.symm.trans (congrArg f h)
      have ex : ¬(f x = a ∨ f x = b ∨ f x = c ∨ f x = d) := by
        rintro (h | h | h | h)
        · exact e (.inr (.inl ((inv _ h).trans fa)))
        · exact e (.inl ((inv _ h).trans fb))
        · exact e (.inr (.inr (.inr ((inv _ h).trans fc))))
        · exact e (.inr (.inr (.inl ((inv _ h).trans fd))))
      simp only [not_or] at e ex
      simp [w,e.1,e.2.1,e.2.2.1,e.2.2.2,ex.1,ex.2.1,ex.2.2.1,ex.2.2.2]
  refine ⟨r,w,nr,by omega,kept,?_,fw,?_,?_,?_,?_,?_,?_⟩
  · intro x h
    have ea : x ≠ a := fun e => h (e.symm ▸ ha)
    have eb : x ≠ b := fun e => h (e.symm ▸ hb)
    have ec : x ≠ c := fun e => h (e.symm ▸ hc')
    have ed : x ≠ d := fun e => h (e.symm ▸ hd')
    simp [w,ea,eb,ec,ed]
  · intro x
    by_cases e : x = a ∨ x = b ∨ x = c ∨ x = d
    · rcases e with e | e | e | e
      · rw [e, ga, wc, wa]
      · rw [e, gb, wd, wb]
      · rw [e, gc, wa, wc]; omega
      · rw [e, gd, wb, wd]; omega
    · have inv : ∀ y, g x = y → x = g y :=
        fun y h => (hg x).1.symm.trans (congrArg g h)
      have ex : ¬(g x = a ∨ g x = b ∨ g x = c ∨ g x = d) := by
        rintro (h | h | h | h)
        · exact e (.inr (.inr (.inl ((inv _ h).trans ga))))
        · exact e (.inr (.inr (.inr ((inv _ h).trans gb))))
        · exact e (.inl ((inv _ h).trans gc))
        · exact e (.inr (.inl ((inv _ h).trans gd)))
      simp only [not_or] at e ex
      simp [w,e.1,e.2.1,e.2.2.1,e.2.2.2,ex.1,ex.2.1,ex.2.2.1,ex.2.2.2]
  · intro x y hw
    constructor
    · intro h
      have plus (u) (hu : w u = 1) : u = a ∨ u = b := by
        by_cases e : u = a ∨ u = b
        · exact e
        · simp only [w, if_neg e] at hu
          split at hu <;> omega
      have minus (u) (hu : w u = -1) : u = c ∨ u = d := by
        by_cases e : u = c ∨ u = d
        · exact e
        · simp only [w, if_neg e] at hu
          split at hu <;> omega
      have options : w x = 1 ∨ w x = -1 := by
        by_cases p : x = a ∨ x = b <;> by_cases q : x = c ∨ x = d <;>
          simp [w,p,q] at hw ⊢
      rcases options with h' | h'
      · rcases plus x h' with e | e <;> rcases plus y (h.symm.trans h') with u | u
        · exact Or.inl (e.trans u.symm)
        · exact Or.inr ((congrArg f e).trans (fa.trans u.symm))
        · exact Or.inr ((congrArg f e).trans (fb.trans u.symm))
        · exact Or.inl (e.trans u.symm)
      · rcases minus x h' with e | e <;> rcases minus y (h.symm.trans h') with u | u
        · exact Or.inl (e.trans u.symm)
        · exact Or.inr ((congrArg f e).trans (fc.trans u.symm))
        · exact Or.inr ((congrArg f e).trans (fd.trans u.symm))
        · exact Or.inl (e.trans u.symm)
    · rintro (e | e)
      · exact congrArg w e
      · exact (fw x).symm.trans (congrArg w e)
  · have e := cutNz w
    rw [wa,wb,wc,wd,noHits r w zero] at e
    simp [hit] at e
    omega
  · rw [cut,wa,wb,wc,wd,total_zero r w zero]
    omega
  · intro x
    dsimp [w]
    (repeat' split) <;> omega
  · intro v off
    have va := off a (fun h => by have e := zero a h; omega)
    have vb := off b (fun h => by have e := zero b h; omega)
    have vc := off c (fun h => by have e := zero c h; omega)
    have vd := off d (fun h => by have e := zero d h; omega)
    have e := cutNz v
    have t := cut v
    simp [va,vb,vc,vd,hit] at e t
    omega

/-! Restoring a square appends two slots. A sign of +1 puts the positive
pair first, and a sign of -1 puts the negative pair first. -/
private def place (m : Nat) (ε w : Int) (p : Nat) : Nat :=
  if w = 0 then p else if w = ε then m else m+1

private theorem place_lt (m : Nat) (ε w : Int) (p : Nat)
    (old : w = 0 → p < m) : place m ε w p < m+2 := by
  unfold place
  split
  · rename_i h
    have := old h
    omega
  · split <;> omega

private theorem place_eq (m : Nat) (ε u v : Int) (p q : Nat)
    (sign : ε = 1 ∨ ε = -1) (hu : -1 ≤ u ∧ u ≤ 1) (hv : -1 ≤ v ∧ v ≤ 1)
    (hp : u = 0 → p < m) (hq : v = 0 → q < m) :
    place m ε u p = place m ε v q ↔ u = v ∧ (u = 0 → p = q) := by
  constructor
  · intro h
    have e : u = v := by
      by_cases a : u = 0
      · have := hp a
        simp only [place,if_pos a] at h
        split at h
        · omega
        · split at h <;> omega
      by_cases b : v = 0
      · have := hq b
        simp only [place,if_pos b,if_neg a] at h
        split at h <;> omega
      simp only [place,if_neg a,if_neg b] at h
      (repeat' split at h) <;> omega
    refine ⟨e,?_⟩
    intro hu0
    simpa [place,← e,hu0] using h
  · rintro ⟨e,h⟩
    subst v
    by_cases a : u = 0
    · rw [h a]
    · simp [place,a]

private theorem place_diff (m : Nat) (ε w : Int) (p q : Nat)
    (sign : ε = 1 ∨ ε = -1) (hw : -1 ≤ w ∧ w ≤ 1) (ne : w ≠ 0) :
    (place m ε (-w) q : Int) - place m ε w p = w * ε ∧
    (place m ε (-w) q = place m ε w p + 1 ∨
      place m ε w p = place m ε (-w) q + 1) := by
  have hs : w = 1 ∨ w = -1 := by omega
  rcases sign with h | h <;> rcases hs with e | e <;>
    simp [place,h,e] <;> omega

private structure Built (f g : Fin n → Fin n) (l : List (Fin n))
    (cols : List (Fin n → Int)) : Prop where
  nd : cols.Nodup
  off : ∀ c ∈ cols, ∀ x, x ∉ l → c x = 0
  stats : ∀ c ∈ cols, nz l c = 4 ∧ total l c = 0 ∧ ∀ x, -1 ≤ c x ∧ c x ≤ 1
  rows : ∀ x ∈ l, nz cols (fun c => c x) = 1
  order : ∀ z : (Fin n → Int) → Int, (∀ c ∈ cols, z c = 1 ∨ z c = -1) →
    ∃ pos : Fin n → Nat, (∀ x ∈ l, pos x < l.length/2) ∧
      (∀ x ∈ l, ∀ y ∈ l, pos x = pos y ↔ x = y ∨ f x = y) ∧
      ∀ x ∈ l, (pos (g x) : Int) - pos x = total cols (fun c => c x * z c) ∧
        (pos (g x) = pos x + 1 ∨ pos x = pos (g x) + 1)

private theorem restore {f g : Fin n → Fin n} {l r : List (Fin n)}
    {cols : List (Fin n → Int)} {w : Fin n → Int}
    (h : Removed f g l r w) (t : Built f g r cols) :
    Built f g l (w :: cols) := by
  have outside (x) (hw : w x ≠ 0) : x ∉ r :=
    fun hx => hw ((h.kept x).mp hx).2
  have zeros (x) (hw : w x ≠ 0) : ∀ c ∈ cols, c x = 0 :=
    fun c hc => t.off c hc x (outside x hw)
  constructor
  · apply List.nodup_cons.mpr
    refine ⟨?_, t.nd⟩
    intro hw
    have e := noHits r w (fun x hx => ((h.kept x).mp hx).2)
    have u := (t.stats w hw).1
    omega
  · intro c hc
    rcases List.mem_cons.mp hc with e | e
    · subst c
      exact h.off
    · intro x hx
      exact t.off c e x (fun hh => hx ((h.kept x).mp hh).1)
  · intro c hc
    rcases List.mem_cons.mp hc with e | e
    · subst c
      exact ⟨h.size,h.balanced,h.small⟩
    · obtain ⟨cnt,sum⟩ := h.lift c (t.off c e)
      rw [cnt,sum]
      exact t.stats c e
  · intro x hx
    rw [stepNz]
    by_cases hw : w x = 0
    · rw [if_pos hw]
      exact t.rows x ((h.kept x).mpr ⟨hx,hw⟩)
    · rw [if_neg hw,noHits cols _ (zeros x hw)]
  · intro z hz
    have sign := hz w (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨p,bound,pair,diff⟩ := t.order z
      (fun c hc => hz c (List.mem_cons.mpr (Or.inr hc)))
    have old (x) (hx : x ∈ l) (hw : w x = 0) : p x < r.length/2 :=
      bound x ((h.kept x).mpr ⟨hx,hw⟩)
    let pos := fun x => place (r.length/2) (z w) (w x) (p x)
    refine ⟨pos,?_,?_,?_⟩
    · intro x hx
      have e : l.length/2 = r.length/2+2 := by have := h.shorter; omega
      rw [e]
      exact place_lt _ _ _ _ (old x hx)
    · intro x hx y hy
      dsimp only [pos]
      rw [place_eq _ _ _ _ _ _ sign (h.small x) (h.small y) (old x hx) (old y hy)]
      by_cases hw : w x = 0
      · constructor
        · rintro ⟨e,hp⟩
          exact (pair x ((h.kept x).mpr ⟨hx,hw⟩) y
            ((h.kept y).mpr ⟨hy,e.symm.trans hw⟩)).mp (hp hw)
        · intro e
          have eq : w x = w y := by
            rcases e with eq | eq
            · exact congrArg w eq
            · exact (h.invariant x).symm.trans (congrArg w eq)
          exact ⟨eq,fun _ => (pair x ((h.kept x).mpr ⟨hx,hw⟩) y
            ((h.kept y).mpr ⟨hy,eq.symm.trans hw⟩)).mpr e⟩
      · simp [hw,h.pair x y hw]
    · intro x hx
      dsimp only [pos]
      rw [h.flip x,total_cons]
      by_cases hw : w x = 0
      · simpa [place,hw] using diff x ((h.kept x).mpr ⟨hx,hw⟩)
      · have zero : total cols (fun c => c x * z c) = 0 :=
          total_zero _ _ (fun c hc => by rw [zeros x hw c hc,Int.zero_mul])
        rw [zero, Int.add_zero]
        exact place_diff _ _ _ _ _ sign (h.small x) hw

private theorem extractAll (f g : Fin n → Fin n)
    (hf : ∀ x, f (f x) = x ∧ f x ≠ x) (hg : ∀ x, g (g x) = x ∧ g x ≠ x)
    (hd : ∀ x, f x ≠ g x) (hc : ∀ x, f (g x) = g (f x)) :
    ∀ k, ∀ l : List (Fin n), l.length = k → l.Nodup →
    (∀ x ∈ l, f x ∈ l ∧ g x ∈ l) → ∃ cols, Built f g l cols := by
  intro k
  induction k using Nat.strongRecOn
  rename_i k ih
  intro l len nd closed
  cases l with
  | nil =>
    refine ⟨[], by simp, by simp, by simp, by simp, ?_⟩
    intro z _
    exact ⟨fun _ => 0, by simp⟩
  | cons a tail =>
    obtain ⟨r,w,nr,h⟩ := peel f g hf hg hd hc (a :: tail) nd closed a (by simp)
    have smaller : r.length < k := by have := h.shorter; omega
    have stable : ∀ x ∈ r, f x ∈ r ∧ g x ∈ r := by
      intro x hx
      obtain ⟨xl,hw⟩ := (h.kept x).mp hx
      obtain ⟨xf,xg⟩ := closed x xl
      exact ⟨(h.kept _).mpr ⟨xf,(h.invariant x).trans hw⟩,
        (h.kept _).mpr ⟨xg, by rw [h.flip,hw,Int.neg_zero]⟩⟩
    obtain ⟨cols,t⟩ := ih r.length smaller r rfl nr stable
    exact ⟨w :: cols,restore h t⟩

/-- A signed partition and an order realizing every choice of signs. -/
theorem blocks (f g : Fin n → Fin n)
    (hf : ∀ x, f (f x) = x ∧ f x ≠ x) (hg : ∀ x, g (g x) = x ∧ g x ≠ x)
    (hd : ∀ x, f x ≠ g x) (hc : ∀ x, f (g x) = g (f x)) :
    ∃ cols, HasBlocks f g cols := by
  obtain ⟨cols,t⟩ := extractAll f g hf hg hd hc _ (List.finRange n) rfl
    (List.nodup_finRange n) (fun _ _ => ⟨List.mem_finRange _,List.mem_finRange _⟩)
  refine ⟨cols,t.nd,t.stats,fun x => t.rows x (List.mem_finRange x),?_⟩
  intro z hz
  obtain ⟨p,bound,pair,diff⟩ := t.order z hz
  exact ⟨p,fun x => by simpa using bound x (List.mem_finRange x),
    fun x y => pair x (List.mem_finRange x) y (List.mem_finRange y),
    fun x => (diff x (List.mem_finRange x)).1,fun x => (diff x (List.mem_finRange x)).2⟩

end FourCycles.Blocks


/-! Different rounds can use the same column. Tag each column with
its own round so the rounding lemma can choose its sign independently. -/
namespace FourCycles.Season
open FourCycles.Float

variable {A : Type}

private def collect (pool : Nat → List A) : List Nat → List (Nat × A)
  | [] => []
  | i :: is => (pool i).map (fun a => (i,a)) ++ collect pool is

private theorem collect_mem (pool : Nat → List A) (is : List Nat) (u : Nat × A) :
    u ∈ collect pool is ↔ u.1 ∈ is ∧ u.2 ∈ pool u.1 := by
  induction is with
  | nil => simp [collect]
  | cons i is ih =>
    rw [collect,List.mem_append,ih,List.mem_cons]
    constructor
    · rintro (ha|⟨h1,h2⟩)
      · obtain ⟨x,hx,hu⟩ := List.mem_map.mp ha
        subst u
        exact ⟨Or.inl rfl,hx⟩
      · exact ⟨Or.inr h1,h2⟩
    · rintro ⟨h|h,h2⟩
      · left
        exact List.mem_map.mpr ⟨u.2,h ▸ h2,by rw [← h]⟩
      · exact Or.inr ⟨h,h2⟩

private theorem tag_nd (i : Nat) (l : List A) (hd : l.Nodup) :
    (l.map (fun a => (i,a))).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.nodup_cons.mp hd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hl⟩
    intro h
    obtain ⟨b,hb,e⟩ := List.mem_map.mp h
    have eq : b = a := congrArg Prod.snd e
    exact ha (eq ▸ hb)

private theorem collect_nd (pool : Nat → List A) (is : List Nat) (hd : is.Nodup)
    (hp : ∀ i ∈ is, (pool i).Nodup) : (collect pool is).Nodup := by
  induction is with
  | nil => simp [collect]
  | cons i is ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hd
    rw [collect,List.nodup_append]
    refine ⟨tag_nd _ _ (hp i (by simp)),ih hl (fun j hj => hp j (by simp [hj])),?_⟩
    intro a ha b hb e
    obtain ⟨x,_,h⟩ := List.mem_map.mp ha
    rw [← e,← h] at hb
    exact hi ((collect_mem pool is _).mp hb).1

private theorem total_collect (pool : Nat → List A) (is : List Nat)
    (F : Nat × A → Int) :
    total (collect pool is) F =
      total is (fun i => total (pool i) (fun a => F (i,a))) := by
  induction is with
  | nil => simp [collect]
  | cons i is ih =>
    rw [collect,total_cons,← ih]
    simp [total, List.map_map,Function.comp_def]

private theorem distinct {n : Nat} {f : Nat → Fin n → Fin n}
    (hf : Timed.Factorization f) {i j : Nat} (hi : i < n-1) (hj : j < n-1)
    (ne : i ≠ j) (x : Fin n) : f i x ≠ f j x := by
  intro eq
  obtain ⟨_,_,_,hu⟩ := hf.2 x (f i x) (Ne.symm (hf.1 i hi x).2)
  exact ne ((hu i hi rfl).trans (hu j hj eq.symm).symm)

/-- The first two rounds already imply the parity needed in Proposition 6. -/
private theorem evenTeams {n : Nat} {f : Nat → Fin n → Fin n}
    (hn : 4 ≤ n) (hf : Timed.Factorization f)
    (h : ∀ x, f 0 (f 1 x) = f 1 (f 0 x)) : n%2 = 0 := by
  have h0 : 0 < n-1 := by omega
  have h1 : 1 < n-1 := by omega
  obtain ⟨l,nd,len,mem⟩ := Necessity.enumerate (n := n) n (Nat.le_refl n)
  have full : ∀ x, x ∈ l := fun x => (mem x).mpr x.isLt
  have hc := Necessity.orbitCount (f 0) (f 1) (fun x => (hf.1 0 h0 x).1)
    (fun x => (hf.1 1 h1 x).1) h (fun x => (hf.1 0 h0 x).2)
    (fun x => (hf.1 1 h1 x).2) (distinct hf h1 h0 (by omega)) n l len nd
    (fun _ _ => ⟨full _, full _⟩)
  omega

end FourCycles.Season


/-! Choose all block orientations in one system. The last round has a
partner for purposes of ordering its games, but contributes no column to
the first season's rest differences. -/
namespace FourCycles.Season

open FourCycles.Float FourCycles.Blocks
set_option maxHeartbeats 2000000
variable {n : Nat}

private theorem chooseBelow {A : Type} (b : Nat) (a : A)
    (P : Nat → A → Prop) (h : ∀ i, i < b → ∃ v, P i v) :
    ∃ t : Nat → A, ∀ i, i < b → P i (t i) := by
  refine ⟨fun i => if hi : i < b then Classical.choose (h i hi) else a, ?_⟩
  intro i hi
  simp only [dif_pos hi]
  exact Classical.choose_spec (h i hi)

def D (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) (x : Fin n) (i : Nat) : Int :=
  (pos i (f (i+1) x) : Int) - pos i x

def Target (f : Nat → Fin n → Fin n) (q : Nat → Nat) : Prop :=
  (∀ i, i+1 < n-1 → q i = i+1) ∧
  (∀ i, i < n-1 → q i < n-1 ∧ i ≠ q i ∧ ∀ x, f i (f (q i) x) = f (q i) (f i x))

theorem positions {f : Nat → Fin n → Fin n} {q : Nat → Nat}
    (hf : Timed.Factorization f) (hq : Target f q) :
    ∃ pos : Nat → Fin n → Nat, Timed.Linear f pos ∧
      (∀ i, i < n-1 → ∀ x, Timed.Consecutive (pos i x) (pos i (f (q i) x))) ∧
      ∀ x, -6 < total (List.range (n-2)) (D f pos x) ∧
        total (List.range (n-2)) (D f pos x) < 6 := by
  classical
  obtain ⟨pool,hpool⟩ := chooseBelow (n-1) ([] : List (Fin n → Int))
    (fun i => HasBlocks (f i) (f (q i))) (by
      intro i hi
      obtain ⟨hj,ne,hc⟩ := hq.2 i hi
      exact blocks (f i) (f (q i)) (hf.1 i hi) (hf.1 (q i) hj) (distinct hf hi hj ne) hc)
  let I := List.range (n-2)
  let C := collect pool I
  let M := fun (x : Fin n) (u : Nat × (Fin n → Int)) => u.2 x
  have hi' (i : Nat) (hi : i ∈ I) : i < n-1 := by
    have h := List.mem_range.mp hi
    omega
  have hC : C.Nodup := collect_nd pool I List.nodup_range
    (fun i hi => (hpool i (hi' i hi)).1)
  have block (u : Nat × (Fin n → Int)) (hu : u ∈ C) :
      nz (List.finRange n) u.2 = 4 ∧ total (List.finRange n) u.2 = 0 ∧
        ∀ x, -1 ≤ u.2 x ∧ u.2 x ≤ 1 := by
    obtain ⟨hi,hc⟩ := (collect_mem pool I u).mp hu
    exact (hpool _ (hi' _ hi)).2.1 u.2 hc
  obtain ⟨z,hz,hbal⟩ := balance (List.finRange n) C M (List.nodup_finRange n) hC
    (fun x _ u hu => (block u hu).2.2 x)
    (fun u hu => (block u hu).1) (fun u hu => (block u hu).2.1)
  let signs := fun (i : Nat) (c : Fin n → Int) => if i < n-2 then z (i,c) else 1
  have hs (i : Nat) (c : Fin n → Int) (hc : c ∈ pool i) :
      signs i c = 1 ∨ signs i c = -1 := by
    unfold signs
    split
    · next h => exact hz (i,c) ((collect_mem pool I (i,c)).mpr ⟨List.mem_range.mpr h,hc⟩)
    · exact Or.inl rfl
  obtain ⟨pos,hpos⟩ := chooseBelow (n-1) (fun _ : Fin n => (0 : Nat))
    (fun i p => (∀ x, p x < n/2) ∧
      (∀ x y, p x = p y ↔ x = y ∨ f i x = y) ∧
      (∀ x, (p (f (q i) x) : Int) - p x = total (pool i) (fun c => c x * signs i c)) ∧
      (∀ x, p (f (q i) x) = p x + 1 ∨ p x = p (f (q i) x) + 1))
    (fun i hi => (hpool i hi).2.2.2 (signs i) (hs i))
  have adj (i : Nat) (hi : i < n-1) (x : Fin n) :
      Timed.Consecutive (pos i x) (pos i (f (q i) x)) := by
    have h := (hpos i hi).2.2.2 x
    unfold Timed.Consecutive
    omega
  refine ⟨pos, ⟨fun i hi => (hpos i hi).1, fun i hi => (hpos i hi).2.1, ?_⟩, adj, ?_⟩
  · intro i hi x
    rw [← hq.1 i hi]
    exact adj i (by omega) x
  · intro x
    have eq : total I (D f pos x) = total C (fun u => M x u * z u) := by
      unfold C
      rw [total_collect]
      apply total_congr
      intro i hi
      have h : i < n-2 := List.mem_range.mp hi
      have hb := (hpos i (hi' i hi)).2.2.1 x
      rw [hq.1 i (by omega)] at hb
      simpa only [M,signs,if_pos h,D] using hb
    rw [show total (List.range (n-2)) (D f pos x) = _ from eq]
    exact hbal x (List.mem_finRange x)

end FourCycles.Season


/-!
Counting the two rest roles. For each player there is one game per round.
Read that game's actual rest differences, including the tied debuts.
-/
namespace FourCycles.Season
open FourCycles.Float
noncomputable section
variable {n : Nat} {f : Nat → Fin n → Fin n} {pos : Nat → Fin n → Nat}

def margin (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) (x : Fin n) (i : Nat) : Int :=
  let t := Timed.slot pos i x
  (Timed.rest (Timed.play pos) t x : Int) - Timed.rest (Timed.play pos) t (f i x)

def plus (a : Nat → Int) (is : List Nat) := (is.filter (fun i => decide (0 < a i))).length
def minus (a : Nat → Int) (is : List Nat) := (is.filter (fun i => decide (a i < 0))).length

def longer (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) (x : Fin n) : Nat :=
  plus (margin f pos x) (List.range (n-1))
def shorter (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) (x : Fin n) : Nat :=
  minus (margin f pos x) (List.range (n-1))

theorem meet (hp : Timed.Linear f pos) {i : Nat} (hi : i < n-1) (x : Fin n) :
    Timed.slot pos i (f i x) = Timed.slot pos i x := by
  rw [Timed.slot_first pos hi,Timed.slot_first pos hi,
    (hp.2.1 i hi x (f i x)).mpr (Or.inr rfl)]

theorem initial (hn : 4 ≤ n) (hp : Timed.Linear f pos) (x : Fin n) :
    margin f pos x 0 = 0 := by
  have zero (y : Fin n) :
      Timed.last (Timed.play pos) (Timed.slot pos 0 y) y = 0 := by
    have h := Timed.last_same (Timed.play pos) y (Nat.zero_le (Timed.slot pos 0 y))
      (by rw [Timed.count_slot hn hp]; rfl)
    exact h
  have h := zero (f 0 x)
  rw [meet hp (by omega)] at h
  unfold margin Timed.rest
  simp only [zero x,h,Int.sub_self]

theorem later (hn : 4 ≤ n) (hp : Timed.Linear f pos) (x : Fin n)
    {i : Nat} (hi : i+1 < n-1) : margin f pos x (i+1) = D f pos x i := by
  let t := Timed.slot pos (i+1) x
  let y := f (i+1) x
  have hx := Timed.prev hn hp i x
  have hy := Timed.prev hn hp i (f (i+1) x)
  rw [meet hp hi] at hy
  have bx := Timed.last_le (Timed.play pos) t x
  have by' := Timed.last_le (Timed.play pos) t y
  rw [Timed.slot_first pos (show i < n-1 by omega)] at hx hy
  change ((t - Timed.last (Timed.play pos) t x : Nat) : Int) -
    ((t - Timed.last (Timed.play pos) t y : Nat) : Int) =
    (pos i y : Int) - pos i x
  dsimp [t,y] at *
  omega

private theorem scoreAux (a d : Nat → Int) (is : List Nat)
    (h : ∀ i ∈ is, a (i+1) = d i ∧ (d i = 1 ∨ d i = -1)) :
    plus a (is.map Nat.succ) + minus a (is.map Nat.succ) = is.length ∧
    (plus a (is.map Nat.succ) : Int) - minus a (is.map Nat.succ) = total is d := by
  induction is with
  | nil => simp [plus,minus]
  | cons i is ih =>
    obtain ⟨eq,h1⟩ := h i (by simp)
    have e := ih (fun j hj => h j (by simp [hj]))
    unfold plus minus at e ⊢
    rcases h1 with h1 | h1 <;> simp [eq,h1] <;> omega

theorem score (hn : 4 ≤ n) (hp : Timed.Linear f pos) (x : Fin n) :
    longer f pos x + shorter f pos x = n-2 ∧
    (longer f pos x : Int) - shorter f pos x = total (List.range (n-2)) (D f pos x) := by
  have h := scoreAux (margin f pos x) (D f pos x) (List.range (n-2)) (by
    intro i hi
    have h1 := List.mem_range.mp hi
    have h2 : i+1 < n-1 := by omega
    refine ⟨later hn hp x h2, ?_⟩
    have adj := hp.2.2 i h2 x
    unfold Timed.Consecutive at adj
    unfold D
    omega)
  rw [List.length_range] at h
  unfold longer shorter
  rw [show n-1 = (n-2)+1 by omega,List.range_succ_eq_map]
  simpa [plus,minus,initial hn hp x] using h

def Fair (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat) : Prop :=
  ∀ x, longer f pos x + shorter f pos x = n-2 ∧
    longer f pos x ≤ shorter f pos x + 4 ∧ shorter f pos x ≤ longer f pos x + 4 ∧
    (8 ≤ n → (n-6)/2 ≤ longer f pos x ∧ (n-6)/2 ≤ shorter f pos x)

theorem fair_of_sum (hn : 4 ≤ n) (he : n%2 = 0) (hp : Timed.Linear f pos)
    (h : ∀ x, -6 < total (List.range (n-2)) (D f pos x) ∧
      total (List.range (n-2)) (D f pos x) < 6) : Fair f pos := by
  intro x
  obtain ⟨a,b⟩ := score hn hp x
  have e := h x
  omega

end
end FourCycles.Season


/-!
The two results for sport. The first uses only linear adjacency and allows
the final round to be ordered using its predecessor. For a cyclic order
we instead use the first round as the successor of the last. This makes
the same fair season repeatable.
-/
namespace FourCycles.Season
variable {n : Nat}

/-- The hypothesis of Proposition 6. The final and initial rounds
need not form squares together. -/
def LinearSquares (f : Nat → Fin n → Fin n) : Prop :=
  Timed.Factorization f ∧ ∀ i, i+1 < n-1 → ∀ x, Square (f i) (f (i+1)) x

/-- Proposition 6, for any linearly compatible ordered one-factorization.
The positions specify an order for the given factors, and the counts in
Fair refer to the rests computed from those positions. -/
theorem sharing (hn : 4 ≤ n) {f : Nat → Fin n → Fin n} (h : LinearSquares f) :
    ∃ pos : Nat → Fin n → Nat, Timed.Linear f pos ∧
      Timed.Optimal (Timed.play pos) ∧ Fair f pos := by
  obtain ⟨hf,squares⟩ := h
  have step (i : Nat) (hi : i+1 < n-1) (x : Fin n) :
      f i (f (i+1) x) = f (i+1) (f i x) :=
    (square_iff (hf.1 i (by omega)) (hf.1 (i+1) hi)
      (distinct hf (by omega) hi (by omega)) x).mp (squares i hi x)
  have he := evenTeams hn hf (step 0 (by omega))
  let q := fun i : Nat => if i+1 < n-1 then i+1 else i-1
  have target : Target f q := by
    constructor
    · intro i hi
      exact if_pos hi
    · intro i hi
      dsimp [q]
      split
      · next e => exact ⟨e,by omega,step i e⟩
      · refine ⟨by omega,by omega,?_⟩
        intro x
        have e := step (i-1) (by omega) x
        rw [show i-1+1=i by omega] at e
        exact e.symm
  obtain ⟨pos,hp,_,bound⟩ := positions hf target
  exact ⟨pos,hp,Timed.linear_optimal hn he hf hp,fair_of_sum hn he hp bound⟩

/-- A schedule realizing the constructive direction of Theorem 5
and Proposition 6 simultaneously. -/
theorem repeating_fair (hn : 4 ≤ n) (hd : 4 ∣ n) :
    ∃ (f : Nat → Fin n → Fin n) (pos : Nat → Fin n → Nat),
      CyclicFactorization n f ∧ Timed.Indexed f pos ∧
      Timed.Optimal (Timed.play pos) ∧ Timed.Repeats (Timed.play pos) ∧ Fair f pos := by
  have he : n%2 = 0 := by omega
  obtain ⟨f,hf⟩ := (four_cycles n hn).mpr hd
  have fac : Timed.Factorization f := ⟨hf.1,hf.2.1⟩
  let q := fun i : Nat => if i+1 = n-1 then 0 else i+1
  have target : Target f q := by
    constructor
    · intro i hi
      exact if_neg (by omega)
    · intro i hi
      exact ⟨by dsimp [q]; split <;> omega,by dsimp [q]; split <;> omega,hf.2.2 i hi⟩
  obtain ⟨pos,hp,adj,bound⟩ := positions fac target
  have idx : Timed.Indexed f pos := ⟨hp.1,hp.2.1,adj⟩
  exact ⟨f,pos,(graph_iff hn f).mpr hf,idx,Timed.linear_optimal hn he fac hp,
    Timed.repeats hn idx,fair_of_sum hn he hp bound⟩

/-- Theorem 5. Existence is tested for a single season, without
any cyclic condition in the necessity direction. -/
theorem single_court (n : Nat) (hn : 4 ≤ n) (he : n%2 = 0) :
    (∃ s : Nat → Fin n → Prop, Timed.Optimal s) ↔ 4 ∣ n := by
  constructor
  · rintro ⟨s,h⟩
    exact Timed.necessity hn he h
  · intro hd
    obtain ⟨_,pos,_,_,opt,_⟩ := repeating_fair hn hd
    exact ⟨Timed.play pos,opt⟩

end FourCycles.Season

#print axioms FourCycles.Season.single_court
#print axioms FourCycles.Season.repeating_fair
#print axioms FourCycles.Season.sharing


/-! The seven rows in the eight-team example. The first two arrays give
opponent and game position by team. The inverse array certifies that
every pair occurs exactly once. All indices start at zero. -/
namespace FourCycles.Example
open Doubling Timed FourCycles.Season

def opponent (i : Nat) (x : Fin 8) : Fin 8 :=
  pick (0 : Fin 8) (match i with
    | 0 => [4, 5, 6, 7, 0, 1, 2, 3]
    | 1 => [5, 4, 7, 6, 1, 0, 3, 2]
    | 2 => [1, 0, 3, 2, 5, 4, 7, 6]
    | 3 => [6, 7, 4, 5, 2, 3, 0, 1]
    | 4 => [2, 3, 0, 1, 6, 7, 4, 5]
    | 5 => [7, 6, 5, 4, 3, 2, 1, 0]
    | 6 => [3, 2, 1, 0, 7, 6, 5, 4]
    | _ => []) x.val

def place (i : Nat) (x : Fin 8) : Nat :=
  pick 0 (match i with
    | 0 => [0, 1, 2, 3, 0, 1, 2, 3]
    | 1 => [0, 1, 2, 3, 1, 0, 3, 2]
    | 2 => [1, 1, 3, 3, 2, 2, 0, 0]
    | 3 => [1, 3, 0, 2, 0, 2, 1, 3]
    | 4 => [0, 2, 0, 2, 3, 1, 3, 1]
    | 5 => [0, 2, 3, 1, 1, 3, 2, 0]
    | 6 => [0, 2, 2, 0, 1, 3, 3, 1]
    | _ => []) x.val

private def roundOf (x y : Fin 8) : Nat :=
  pick 0 (match x.val with
    | 0 => [0, 2, 4, 6, 0, 1, 3, 5]
    | 1 => [2, 0, 6, 4, 1, 0, 5, 3]
    | 2 => [4, 6, 0, 2, 3, 5, 0, 1]
    | 3 => [6, 4, 2, 0, 5, 3, 1, 0]
    | 4 => [0, 1, 3, 5, 0, 2, 4, 6]
    | 5 => [1, 0, 5, 3, 2, 0, 6, 4]
    | 6 => [3, 5, 0, 1, 4, 6, 0, 2]
    | 7 => [5, 3, 1, 0, 6, 4, 2, 0]
    | _ => []) y.val

def difference (x : Fin 8) : Int := pick 0 [2, -2, 2, -2, 0, 0, 0, 0] x.val

set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

theorem good : Good 8 opponent := by
  apply certificate_good (round := roundOf)
  unfold Certificate
  decide

theorem ordering : Indexed opponent place := by
  have hb : ∀ i : Fin 7, ∀ x : Fin 8, place i.val x < 4 := by decide
  have he : ∀ i : Fin 7, ∀ x y : Fin 8,
      place i.val x = place i.val y ↔ x = y ∨ opponent i.val x = y := by decide
  have ha : ∀ i : Fin 7, ∀ x : Fin 8,
      let y := opponent (if i.val+1 = 7 then 0 else i.val+1) x
      place i.val x + 1 = place i.val y ∨ place i.val y + 1 = place i.val x := by decide
  exact ⟨fun i hi => hb ⟨i,hi⟩,fun i hi => he ⟨i,hi⟩,fun i hi => ha ⟨i,hi⟩⟩

theorem imbalance (x : Fin 8) :
    (longer opponent place x : Int) - shorter opponent place x = difference x := by
  have e : ∀ y : Fin 8, FourCycles.Float.total (List.range 6) (D opponent place y) =
      difference y := by decide
  exact (score (by decide) ordering.linear x).2.trans (e x)

theorem table : Optimal (play place) ∧ Repeats (play place) ∧ Fair opponent place := by
  have h : ∀ x : Fin 8, -6 < difference x ∧ difference x < 6 := by decide
  refine ⟨linear_optimal (by decide) (by decide) ⟨good.1,good.2.1⟩ ordering.linear,
    repeats (by decide) ordering, fair_of_sum (by decide) (by decide) ordering.linear ?_⟩
  intro x
  have e := (score (by decide) ordering.linear x).2.symm.trans (imbalance x)
  rw [e]
  exact h x

end FourCycles.Example
#print axioms FourCycles.Example.table



#print axioms FourCycles.Float.balance
#print axioms FourCycles.Example.imbalance
