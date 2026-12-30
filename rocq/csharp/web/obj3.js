// Start .NET and hand its entry point to whoever set a property "obj3" on the
// global object, as the OCaml build does. Runs in a worker and under Node.
(async () => {
  // .NET takes a worker with a message handler for one of its own threads,
  // and waits for ever, unless this is set.
  globalThis.dotnetSidecar = true;
  const { dotnet } = await import("./_framework/dotnet.js");
  // The interpreter makes many short-lived objects: a larger nursery pays off.
  const { getAssemblyExports, getConfig } = await dotnet
    .withEnvironmentVariable("MONO_GC_PARAMS", "nursery-size=16m").create();
  const { Browser } = await getAssemblyExports(getConfig().mainAssemblyName);
  globalThis.obj3 = Browser.Dispatch;
})();
