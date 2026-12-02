import Midnight.SHA256.Spec

/-!
The 134-byte statement, the length mainnet `ZswapOutput` hashes. SHA-256 padding adds `0x80`, 49
zero bytes and the bit length 1072 = `0x0430`: three blocks, the last carrying 6 message bytes. The
reference is Clean's `Specs.SHA256.sha256`; `pad_eq_blocks` only names its blocks for the circuit
proofs.
-/
namespace Midnight.SHA256.MultiBlock.Spec

abbrev Message := Vector Nat 134

def Bytes (message : Message) : Prop := ∀ i : Fin 134, message[i] < 256

/-- The message, `0x80`, the zeros and the 64-bit big-endian bit length; 192 bytes. -/
def paddedBytes (message : Message) : List Nat :=
  message.toList ++ [128] ++ List.replicate 49 0 ++ [0, 0, 0, 0, 0, 0, 4, 48]

def blockBytes (message : Message) (index : Nat) : Vector Nat 64 :=
  Vector.mapFinRange 64 fun j => (paddedBytes message).getD (64 * index + j.val) 0

def block (message : Message) (index : Nat) : Vector Nat 16 :=
  Specs.SHA256.bytesToBlock (blockBytes message index)

def blocks (message : Message) : List (Vector Nat 16) :=
  (List.range 3).map (block message)

theorem pad_eq_blocks (message : Message) :
    Specs.SHA256.pad message.toList = blocks message := by
  simp [Specs.SHA256.pad, blocks, block, blockBytes, paddedBytes]

def hashWords (message : Message) : Vector Nat 8 :=
  Specs.SHA256.sha256 message.toList

theorem hashWords_eq_fold (message : Message) :
    hashWords message = (blocks message).foldl Specs.SHA256.compressBlock Specs.SHA256.H0 := by
  rw [hashWords, Specs.SHA256.sha256, pad_eq_blocks]

def digest (message : Message) : SHA256.Spec.Digest :=
  SHA256.Spec.encodeDigest (hashWords message)

theorem digest_byte_lt (message : Message) (i : Fin 32) : (digest message)[i] < 256 :=
  SHA256.Spec.encodeDigest_byte_lt _ i

end Midnight.SHA256.MultiBlock.Spec
