import Kummer

open HalfWindows

example (k C : ℕ) (shift : ℕ → ℕ) (S : Finset ℕ)
    (hs : ∀ x ∈ S, x < 2^k)
    (hw : ∀ x ∈ S, ∀ i < k, (x + shift i) % 2^(i+1) < 2^i + 2*C) :
    S.card ≤ 1 + 2*C*k :=
  dyadic_bound k C shift S hs hw

example (S : Finset ℕ) (k C J : ℕ) (good : ℕ → Bool)
    (h : ∀ j < J, good j = true → ∀ u : ℕ, ∃ shift : ℕ → ℕ,
      ∀ x ∈ S, x / (2^k)^(j+1) = u →
        Pass k C shift (x / (2^k)^j % 2^k)) :
    S.card ≤ (S.image (fun x => x / (2^k)^J)).card *
      ((1 + 2*C*k)^(goodCount good J) * (2^k)^(J - goodCount good J)) :=
  iterated_bound S k C J good h

example {a B h s v r n : ℕ} (hh : 0 < h) (hv : 0 < v)
    (hr : r < B) (hn : a + r*s ≤ n) (hn' : n < a + (r+1)*s)
    (hl : B*v ≤ B*(h*2*s) + v) (hu : B*(h*2*s) ≤ B*v + v)
    (ht : 2*(n % v) < v) :
    (r + (h*2*a/v + (if v ≤ h*2*s then 2 else 1))) % (h*2) < h + 2*1 :=
  perturbed_half hh hv hr hn hn' hl hu ht

example (S : Finset ℕ) (k J : ℕ) (good : ℕ → Bool)
    (v : ℕ → ℕ → ℕ) (h : Periods S k J good v) :
    Blocks S k 1 J good :=
  periods_to_blocks S k J good v h

example (S : Finset ℕ) (k J P : ℕ) (good : ℕ → Bool)
    (v : ℕ → ℕ → ℕ) (h : Periods S k J good v)
    (hS : ∀ x ∈ S, x < P * (2^k)^J) :
    S.card ≤ P * ((1 + 2*k)^(goodCount good J) * (2^k)^(J - goodCount good J)) :=
  period_bound S k J P good v h hS

example {p x e : ℕ} (hp : p.Prime) (he : 0 < e)
    (h : ¬ p ∣ (2*x).choose x) : 2 * (x % p^e) < p^e :=
  no_carry hp he h

example (S : Finset ℕ) (k J P : ℕ) (good : ℕ → Bool)
    (p e : ℕ → ℕ → ℕ)
    (h : ∀ j < J, good j = true → ∀ i < k,
      (p j i).Prime ∧ 0 < e j i ∧
      2^k * (p j i ^ e j i) ≤ 2^k * (2^(i+1)*(2^k)^j) + (p j i ^ e j i) ∧
      2^k * (2^(i+1)*(2^k)^j) ≤ 2^k * (p j i ^ e j i) + (p j i ^ e j i) ∧
      ∀ x ∈ S, ¬ p j i ∣ (2*x).choose x)
    (hS : ∀ x ∈ S, x < P * (2^k)^J) :
    S.card ≤ P * ((1 + 2*k)^(goodCount good J) * (2^k)^(J - goodCount good J)) :=
  missing_prime_bound S k J P good p e h hS

#print axioms dyadic_bound
#print axioms iterated_bound
#print axioms perturbed_half
#print axioms periods_to_blocks
#print axioms period_bound
#print axioms no_carry
#print axioms missing_prime_bound
