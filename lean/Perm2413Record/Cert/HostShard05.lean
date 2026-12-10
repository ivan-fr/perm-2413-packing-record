import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 212..264 (53 hosts). -/
private theorem h_212 : hostCertOK (hostAt 212) = true := by decide +kernel
private theorem h_213 : hostCertOK (hostAt 213) = true := by decide +kernel
private theorem h_214 : hostCertOK (hostAt 214) = true := by decide +kernel
private theorem h_215 : hostCertOK (hostAt 215) = true := by decide +kernel
private theorem h_216 : hostCertOK (hostAt 216) = true := by decide +kernel
private theorem h_217 : hostCertOK (hostAt 217) = true := by decide +kernel
private theorem h_218 : hostCertOK (hostAt 218) = true := by decide +kernel
private theorem h_219 : hostCertOK (hostAt 219) = true := by decide +kernel
private theorem h_220 : hostCertOK (hostAt 220) = true := by decide +kernel
private theorem h_221 : hostCertOK (hostAt 221) = true := by decide +kernel
private theorem h_222 : hostCertOK (hostAt 222) = true := by decide +kernel
private theorem h_223 : hostCertOK (hostAt 223) = true := by decide +kernel
private theorem h_224 : hostCertOK (hostAt 224) = true := by decide +kernel
private theorem h_225 : hostCertOK (hostAt 225) = true := by decide +kernel
private theorem h_226 : hostCertOK (hostAt 226) = true := by decide +kernel
private theorem h_227 : hostCertOK (hostAt 227) = true := by decide +kernel
private theorem h_228 : hostCertOK (hostAt 228) = true := by decide +kernel
private theorem h_229 : hostCertOK (hostAt 229) = true := by decide +kernel
private theorem h_230 : hostCertOK (hostAt 230) = true := by decide +kernel
private theorem h_231 : hostCertOK (hostAt 231) = true := by decide +kernel
private theorem h_232 : hostCertOK (hostAt 232) = true := by decide +kernel
private theorem h_233 : hostCertOK (hostAt 233) = true := by decide +kernel
private theorem h_234 : hostCertOK (hostAt 234) = true := by decide +kernel
private theorem h_235 : hostCertOK (hostAt 235) = true := by decide +kernel
private theorem h_236 : hostCertOK (hostAt 236) = true := by decide +kernel
private theorem h_237 : hostCertOK (hostAt 237) = true := by decide +kernel
private theorem h_238 : hostCertOK (hostAt 238) = true := by decide +kernel
private theorem h_239 : hostCertOK (hostAt 239) = true := by decide +kernel
private theorem h_240 : hostCertOK (hostAt 240) = true := by decide +kernel
private theorem h_241 : hostCertOK (hostAt 241) = true := by decide +kernel
private theorem h_242 : hostCertOK (hostAt 242) = true := by decide +kernel
private theorem h_243 : hostCertOK (hostAt 243) = true := by decide +kernel
private theorem h_244 : hostCertOK (hostAt 244) = true := by decide +kernel
private theorem h_245 : hostCertOK (hostAt 245) = true := by decide +kernel
private theorem h_246 : hostCertOK (hostAt 246) = true := by decide +kernel
private theorem h_247 : hostCertOK (hostAt 247) = true := by decide +kernel
private theorem h_248 : hostCertOK (hostAt 248) = true := by decide +kernel
private theorem h_249 : hostCertOK (hostAt 249) = true := by decide +kernel
private theorem h_250 : hostCertOK (hostAt 250) = true := by decide +kernel
private theorem h_251 : hostCertOK (hostAt 251) = true := by decide +kernel
private theorem h_252 : hostCertOK (hostAt 252) = true := by decide +kernel
private theorem h_253 : hostCertOK (hostAt 253) = true := by decide +kernel
private theorem h_254 : hostCertOK (hostAt 254) = true := by decide +kernel
private theorem h_255 : hostCertOK (hostAt 255) = true := by decide +kernel
private theorem h_256 : hostCertOK (hostAt 256) = true := by decide +kernel
private theorem h_257 : hostCertOK (hostAt 257) = true := by decide +kernel
private theorem h_258 : hostCertOK (hostAt 258) = true := by decide +kernel
private theorem h_259 : hostCertOK (hostAt 259) = true := by decide +kernel
private theorem h_260 : hostCertOK (hostAt 260) = true := by decide +kernel
private theorem h_261 : hostCertOK (hostAt 261) = true := by decide +kernel
private theorem h_262 : hostCertOK (hostAt 262) = true := by decide +kernel
private theorem h_263 : hostCertOK (hostAt 263) = true := by decide +kernel
private theorem h_264 : hostCertOK (hostAt 264) = true := by decide +kernel

theorem shard05_ok (i : Nat) (hlo : 212 ≤ i) (hhi : i < 265) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 212 < 53 := by omega
  have heq : i = 212 + (i - 212) := by omega
  rw [heq]
  match i - 212, hd with
  | 0, _ => exact h_212
  | 1, _ => exact h_213
  | 2, _ => exact h_214
  | 3, _ => exact h_215
  | 4, _ => exact h_216
  | 5, _ => exact h_217
  | 6, _ => exact h_218
  | 7, _ => exact h_219
  | 8, _ => exact h_220
  | 9, _ => exact h_221
  | 10, _ => exact h_222
  | 11, _ => exact h_223
  | 12, _ => exact h_224
  | 13, _ => exact h_225
  | 14, _ => exact h_226
  | 15, _ => exact h_227
  | 16, _ => exact h_228
  | 17, _ => exact h_229
  | 18, _ => exact h_230
  | 19, _ => exact h_231
  | 20, _ => exact h_232
  | 21, _ => exact h_233
  | 22, _ => exact h_234
  | 23, _ => exact h_235
  | 24, _ => exact h_236
  | 25, _ => exact h_237
  | 26, _ => exact h_238
  | 27, _ => exact h_239
  | 28, _ => exact h_240
  | 29, _ => exact h_241
  | 30, _ => exact h_242
  | 31, _ => exact h_243
  | 32, _ => exact h_244
  | 33, _ => exact h_245
  | 34, _ => exact h_246
  | 35, _ => exact h_247
  | 36, _ => exact h_248
  | 37, _ => exact h_249
  | 38, _ => exact h_250
  | 39, _ => exact h_251
  | 40, _ => exact h_252
  | 41, _ => exact h_253
  | 42, _ => exact h_254
  | 43, _ => exact h_255
  | 44, _ => exact h_256
  | 45, _ => exact h_257
  | 46, _ => exact h_258
  | 47, _ => exact h_259
  | 48, _ => exact h_260
  | 49, _ => exact h_261
  | 50, _ => exact h_262
  | 51, _ => exact h_263
  | 52, _ => exact h_264
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
