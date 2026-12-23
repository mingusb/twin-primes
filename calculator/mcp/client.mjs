import {Client} from '@modelcontextprotocol/sdk/client/index.js';
import {StdioClientTransport} from '@modelcontextprotocol/sdk/client/stdio.js';
import {fileURLToPath} from 'node:url';
export async function connect(){
  const client=new Client({name:'twin-research',version:'1.0.0'});
  await client.connect(new StdioClientTransport({command:process.execPath,args:[fileURLToPath(new URL('./server.mjs',import.meta.url))]}));
  return client;
}
export async function ask(client,name,args={}){
  const r=await client.callTool({name,arguments:args});
  if(r.isError)throw new Error(r.content[0].text);
  return r.structuredContent;
}
if(process.argv[1]===fileURLToPath(import.meta.url)){
  const client=await connect();
  try{
    const [, ,name,raw]=process.argv;
    const v=name?await ask(client,name,JSON.parse(raw??'{}')):(await client.listTools()).tools.map(t=>t.name);
    console.log(JSON.stringify(v,null,2));
  } finally{await client.close();}
}
