import Midnight.SHA256.Spec

/-!
The 247-byte statement. 247 ≡ 55 (mod 64), so SHA-256 padding adds `0x80`, no zero bytes and the
bit length 1976 = `0x07B8`: exactly four blocks. The reference is Clean's `Specs.SHA256.sha256`;
`pad_eq_blocks` only names its four blocks for the circuit proofs.
-/
namespace Midnight.SHA256.MultiBlock.Spec

abbrev Message := Vector Nat 247

def Bytes (message : Message) : Prop := ∀ i : Fin 247, message[i] < 256

/-- The message, `0x80` and the 64-bit big-endian bit length; 256 bytes. -/
def paddedBytes (message : Message) : List Nat :=
  message.toList ++ [128] ++ [0, 0, 0, 0, 0, 0, 7, 184]

def blockBytes (message : Message) (index : Nat) : Vector Nat 64 :=
  Vector.mapFinRange 64 fun j => (paddedBytes message).getD (64 * index + j.val) 0

def block (message : Message) (index : Nat) : Vector Nat 16 :=
  Specs.SHA256.bytesToBlock (blockBytes message index)

def blocks (message : Message) : List (Vector Nat 16) :=
  (List.range 4).map (block message)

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
