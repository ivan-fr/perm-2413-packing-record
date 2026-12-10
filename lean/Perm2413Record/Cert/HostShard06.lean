import Perm2413Record.Cert.Tables

namespace Perm2413Record.Cert

/-- Pure-kernel verification of canonical C_4-orbit hosts 265..317 (53 hosts). -/
private theorem h_265 : hostCertOK (hostAt 265) = true := by decide +kernel
private theorem h_266 : hostCertOK (hostAt 266) = true := by decide +kernel
private theorem h_267 : hostCertOK (hostAt 267) = true := by decide +kernel
private theorem h_268 : hostCertOK (hostAt 268) = true := by decide +kernel
private theorem h_269 : hostCertOK (hostAt 269) = true := by decide +kernel
private theorem h_270 : hostCertOK (hostAt 270) = true := by decide +kernel
private theorem h_271 : hostCertOK (hostAt 271) = true := by decide +kernel
private theorem h_272 : hostCertOK (hostAt 272) = true := by decide +kernel
private theorem h_273 : hostCertOK (hostAt 273) = true := by decide +kernel
private theorem h_274 : hostCertOK (hostAt 274) = true := by decide +kernel
private theorem h_275 : hostCertOK (hostAt 275) = true := by decide +kernel
private theorem h_276 : hostCertOK (hostAt 276) = true := by decide +kernel
private theorem h_277 : hostCertOK (hostAt 277) = true := by decide +kernel
private theorem h_278 : hostCertOK (hostAt 278) = true := by decide +kernel
private theorem h_279 : hostCertOK (hostAt 279) = true := by decide +kernel
private theorem h_280 : hostCertOK (hostAt 280) = true := by decide +kernel
private theorem h_281 : hostCertOK (hostAt 281) = true := by decide +kernel
private theorem h_282 : hostCertOK (hostAt 282) = true := by decide +kernel
private theorem h_283 : hostCertOK (hostAt 283) = true := by decide +kernel
private theorem h_284 : hostCertOK (hostAt 284) = true := by decide +kernel
private theorem h_285 : hostCertOK (hostAt 285) = true := by decide +kernel
private theorem h_286 : hostCertOK (hostAt 286) = true := by decide +kernel
private theorem h_287 : hostCertOK (hostAt 287) = true := by decide +kernel
private theorem h_288 : hostCertOK (hostAt 288) = true := by decide +kernel
private theorem h_289 : hostCertOK (hostAt 289) = true := by decide +kernel
private theorem h_290 : hostCertOK (hostAt 290) = true := by decide +kernel
private theorem h_291 : hostCertOK (hostAt 291) = true := by decide +kernel
private theorem h_292 : hostCertOK (hostAt 292) = true := by decide +kernel
private theorem h_293 : hostCertOK (hostAt 293) = true := by decide +kernel
private theorem h_294 : hostCertOK (hostAt 294) = true := by decide +kernel
private theorem h_295 : hostCertOK (hostAt 295) = true := by decide +kernel
private theorem h_296 : hostCertOK (hostAt 296) = true := by decide +kernel
private theorem h_297 : hostCertOK (hostAt 297) = true := by decide +kernel
private theorem h_298 : hostCertOK (hostAt 298) = true := by decide +kernel
private theorem h_299 : hostCertOK (hostAt 299) = true := by decide +kernel
private theorem h_300 : hostCertOK (hostAt 300) = true := by decide +kernel
private theorem h_301 : hostCertOK (hostAt 301) = true := by decide +kernel
private theorem h_302 : hostCertOK (hostAt 302) = true := by decide +kernel
private theorem h_303 : hostCertOK (hostAt 303) = true := by decide +kernel
private theorem h_304 : hostCertOK (hostAt 304) = true := by decide +kernel
private theorem h_305 : hostCertOK (hostAt 305) = true := by decide +kernel
private theorem h_306 : hostCertOK (hostAt 306) = true := by decide +kernel
private theorem h_307 : hostCertOK (hostAt 307) = true := by decide +kernel
private theorem h_308 : hostCertOK (hostAt 308) = true := by decide +kernel
private theorem h_309 : hostCertOK (hostAt 309) = true := by decide +kernel
private theorem h_310 : hostCertOK (hostAt 310) = true := by decide +kernel
private theorem h_311 : hostCertOK (hostAt 311) = true := by decide +kernel
private theorem h_312 : hostCertOK (hostAt 312) = true := by decide +kernel
private theorem h_313 : hostCertOK (hostAt 313) = true := by decide +kernel
private theorem h_314 : hostCertOK (hostAt 314) = true := by decide +kernel
private theorem h_315 : hostCertOK (hostAt 315) = true := by decide +kernel
private theorem h_316 : hostCertOK (hostAt 316) = true := by decide +kernel
private theorem h_317 : hostCertOK (hostAt 317) = true := by decide +kernel

theorem shard06_ok (i : Nat) (hlo : 265 ≤ i) (hhi : i < 318) :
    hostCertOK (hostAt i) = true := by
  have hd : i - 265 < 53 := by omega
  have heq : i = 265 + (i - 265) := by omega
  rw [heq]
  match i - 265, hd with
  | 0, _ => exact h_265
  | 1, _ => exact h_266
  | 2, _ => exact h_267
  | 3, _ => exact h_268
  | 4, _ => exact h_269
  | 5, _ => exact h_270
  | 6, _ => exact h_271
  | 7, _ => exact h_272
  | 8, _ => exact h_273
  | 9, _ => exact h_274
  | 10, _ => exact h_275
  | 11, _ => exact h_276
  | 12, _ => exact h_277
  | 13, _ => exact h_278
  | 14, _ => exact h_279
  | 15, _ => exact h_280
  | 16, _ => exact h_281
  | 17, _ => exact h_282
  | 18, _ => exact h_283
  | 19, _ => exact h_284
  | 20, _ => exact h_285
  | 21, _ => exact h_286
  | 22, _ => exact h_287
  | 23, _ => exact h_288
  | 24, _ => exact h_289
  | 25, _ => exact h_290
  | 26, _ => exact h_291
  | 27, _ => exact h_292
  | 28, _ => exact h_293
  | 29, _ => exact h_294
  | 30, _ => exact h_295
  | 31, _ => exact h_296
  | 32, _ => exact h_297
  | 33, _ => exact h_298
  | 34, _ => exact h_299
  | 35, _ => exact h_300
  | 36, _ => exact h_301
  | 37, _ => exact h_302
  | 38, _ => exact h_303
  | 39, _ => exact h_304
  | 40, _ => exact h_305
  | 41, _ => exact h_306
  | 42, _ => exact h_307
  | 43, _ => exact h_308
  | 44, _ => exact h_309
  | 45, _ => exact h_310
  | 46, _ => exact h_311
  | 47, _ => exact h_312
  | 48, _ => exact h_313
  | 49, _ => exact h_314
  | 50, _ => exact h_315
  | 51, _ => exact h_316
  | 52, _ => exact h_317
  | _ + 53, h => exact absurd h (by omega)

end Perm2413Record.Cert
